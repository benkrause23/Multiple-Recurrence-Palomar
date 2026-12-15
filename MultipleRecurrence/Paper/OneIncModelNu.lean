module

public import MultipleRecurrence.Paper.OneIncreaseDefs
public import MultipleRecurrence.Paper.OneIncModelCharge
public import MultipleRecurrence.Paper.OneIncModelTS
public import MultipleRecurrence.Paper.OneIncModelArith

/-! # Lemma 4.1, Step 3: display (nu)
(C4) Replace each update by its approximation from `adj`; the new summands are `TestSums`, and the
norms of `W - g` and of the majorant `H` are controlled by charging each update to its interval. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncModel

lemma exists_Icc_of_mem_dyadicGrid {P J : Finset ℤ} (h : J ∈ dyadicGrid P) :
    ∃ lo hi : ℤ, J = Finset.Icc lo hi := by
  obtain ⟨-, s, K, k, j, -, -, -, rfl⟩ := Subdivision.mem_dyadicGrid.1 h
  exact ⟨_, _, rfl⟩

open Classical in
/-- The charging estimate for one slot: the `s`-th moment of a sum over the updates of the groups
is controlled by the moments of the individual updates on their full intervals. -/
theorem nu_charge {b : Fin m → ℤ} {C₀ a₀ pstar : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ}
    {Hs : Finset (Finset ℤ)} (co : ChainOutcome b C₀ a₀ pstar P v Hs) (i : Fin m)
    {s c T t : ℝ} (hs : 1 ≤ s) (hT : 0 ≤ T) (ht : 1 ≤ t)
    (hlenT : ∀ A ∈ co.groups, ((co.ups A i).length : ℝ) ≤ T) (hTt : T ≤ t)
    (hmass : ∀ y, ((co.groups.filter fun A => y ∈ A).card : ℝ) ≤ t)
    (good : Update m → Prop) (hgood : ∀ A ∈ co.groups, ∀ U ∈ co.ups A i, good U)
    (δ : Update m → ℤ → ℝ) (Φ : Finset ℤ → ℤ → ℝ)
    (hΦ : ∀ A ∈ co.groups, ∀ y ∈ A, Φ A y = ((co.ups A i).map fun U => c * δ U y).sum) :
    ∑ A ∈ co.groups, ∑ y ∈ A, |Φ A y| ^ s ≤
      t ^ (s - 1) * (T * t) * (|c| ^ s * ∑ U ∈ (co.allUps i).toFinset,
        ∑ y ∈ U.J, if good U then |δ U y| ^ s else 0) := by
  set e : Update m → ℤ → ℝ := fun U y => |c| ^ s * (if good U then |δ U y| ^ s else 0) with he
  have he0 : ∀ U y, 0 ≤ e U y := fun U y => by
    simp only [he]; split_ifs <;> positivity
  have ht0 : 0 < t := by linarith
  have hpt : ∀ A ∈ co.groups, ∀ y ∈ A, |Φ A y| ^ s ≤
      t ^ (s - 1) * ((co.ups A i).map fun U => e U y).sum := by
    intro A hA y hy
    rw [hΦ A hA y hy]
    refine (list_rpow_le (co.ups A i) (fun U => c * δ U y) hs).trans ?_
    have h1 : ((co.ups A i).length : ℝ) ^ (s - 1) ≤ t ^ (s - 1) :=
      Real.rpow_le_rpow (by positivity) ((hlenT A hA).trans hTt) (by linarith)
    have h2 : ((co.ups A i).map fun U => |c * δ U y| ^ s).sum =
        ((co.ups A i).map fun U => e U y).sum := by
      congr 1
      refine List.map_congr_left fun U hU => ?_
      simp only [he, hgood A hA U hU, ↓reduceIte, abs_mul]
      exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    rw [h2]
    have h3 : 0 ≤ ((co.ups A i).map fun U => e U y).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨U, -, rfl⟩ := List.mem_map.1 hx
        exact he0 U y
    exact mul_le_mul_of_nonneg_right h1 h3 |>.trans' le_rfl
  calc ∑ A ∈ co.groups, ∑ y ∈ A, |Φ A y| ^ s
      ≤ ∑ A ∈ co.groups, ∑ y ∈ A, t ^ (s - 1) * ((co.ups A i).map fun U => e U y).sum :=
        Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun y hy => hpt A hA y hy
    _ = t ^ (s - 1) * ∑ A ∈ co.groups, ((co.ups A i).map fun U => ∑ y ∈ A, e U y).sum := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.mul_sum, sum_list_comm]
    _ ≤ t ^ (s - 1) * (T * t * ∑ U ∈ (co.allUps i).toFinset, ∑ y ∈ U.J, e U y) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine charge co.groups (fun A => co.ups A i) (co.allUps i) Update.J hT
          (fun A hA U hU => ?_) hlenT hmass e he0
        obtain ⟨-, -, hAJ, hmem⟩ := co.ups_valid A hA i U hU
        exact ⟨hmem, hAJ⟩
    _ = _ := by
        simp only [he, ← Finset.mul_sum]
        ring

end OneIncModel

end MultilinearJumps

end
