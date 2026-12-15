module

public import MultipleRecurrence.Basecase.RemovalShift

/-! # The localization identity

`localization_identity`: returning from the localized samples `x = x₀ + r`, `y = y₀ - r + s` to
independent samples on the cells costs `O(e^b ζ)` in total (paper, "Localizing the sum"). Averaging
over the centers `(x₀, y₀)`, each fixed `(r, s, s')` is a translation of the two cells (cost `4 t M`
by regularity of `B`, `pointwise_abstract`), and the restriction of `s + s' - r` to `L` costs the
exit probability of the regular set `L` (`prob_exit`). -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]
namespace W56A
open W55B.Measure

lemma pointwise_abstract (P : CellPair Creg N) {a : ZMod N → ℝ} {M : ℝ} (ha : ∀ z, |a z| ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁' : t₁ < 1) (ht₂ : 0 < t₂) (ht₂' : t₂ < 1)
    (L : Finset (ZMod N)) {r σ : ZMod N} (hrL : r ∈ L)
    (hr : r ∈ bohrSet N P.Ω (1 / (Creg * P.Ω.card) * t₁ * P.ω))
    (hσ : σ ∈ bohrSet N P.Ω (1 / (Creg * P.Ω.card) * t₂ * P.ω)) :
    |avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ =>
        locW P.H₁ x₀ L r * locW P.H₂ y₀ L σ * a (x₀ + y₀ + (r + σ))) - P.I a| ≤
      4 * t₁ * M + 4 * t₂ * M + M * (if σ ∈ L then 0 else 1) := by
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha 0)
  set B := bohrSet N P.Ω P.ω with hB
  have hBne : B.Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet _ P.ω_pos.le⟩
  set g : ZMod N → ZMod N → ℝ := fun x y => P.H₁ x * P.H₂ y * a (x + y) with hgdef
  have hg : ∀ x y, |g x y| ≤ M := by
    intro x y
    simp only [hgdef]
    rw [abs_mul, abs_mul, abs_of_nonneg (P.H₁_mem x).1, abs_of_nonneg (P.H₂_mem y).1]
    have h1 := (P.H₁_mem x).2
    have h2 := (P.H₂_mem y).2
    have h3 := ha (x + y)
    have h4 : 0 ≤ P.H₂ y := (P.H₂_mem y).1
    have h5 : 0 ≤ P.H₁ x := (P.H₁_mem x).1
    calc P.H₁ x * P.H₂ y * |a (x + y)| ≤ 1 * 1 * M := by
          gcongr
      _ = M := by ring
  have hI : P.I a = avg B (fun b => avg B (fun b' => g (P.xB + b) (P.yB + b'))) := by
    unfold CellPair.I CellPair.cell₁ CellPair.cell₂
    rw [avg_cell]
    simp_rw [avg_cell]
    rfl
  have hIb : |P.I a| ≤ M := by
    rw [hI]
    exact abs_avg_le_bound hBne fun b => abs_avg_le_bound hBne fun b' => hg _ _
  by_cases hσL : σ ∈ L
  · have hT : avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ =>
        locW P.H₁ x₀ L r * locW P.H₂ y₀ L σ * a (x₀ + y₀ + (r + σ))) =
        avg B (fun b => avg B (fun b' => g (P.xB + b + r) (P.yB + b' + σ))) := by
      unfold CellPair.cell₁ CellPair.cell₂
      rw [avg_cell]
      simp_rw [avg_cell]
      congr 1; funext b; congr 1; funext b'
      simp only [locW, hrL, hσL, ite_true, hgdef]
      congr 2
      ring
    rw [hT, hI, show (if σ ∈ L then (0 : ℝ) else 1) = 0 by simp [hσL]]
    have hs1 : |avg B (fun b => avg B (fun b' => g (P.xB + b + r) (P.yB + b' + σ))) -
        avg B (fun b => avg B (fun b' => g (P.xB + b) (P.yB + b' + σ)))| ≤ 4 * t₁ * M := by
      have := shift_regular P.nonempty P.ω_pos P.ω_le P.regular ht₁ ht₁' hr
        (fun ν => avg B (fun b' => g (P.xB + ν) (P.yB + b' + σ))) (M := M)
        (fun ν => abs_avg_le_bound hBne fun b' => hg _ _)
      simp only [add_assoc] at this ⊢
      exact this
    have hs2 : |avg B (fun b => avg B (fun b' => g (P.xB + b) (P.yB + b' + σ))) -
        avg B (fun b => avg B (fun b' => g (P.xB + b) (P.yB + b')))| ≤ 4 * t₂ * M := by
      rw [avg_sub']
      refine (abs_avg_le' B _).trans ?_
      calc avg B (fun b => |avg B (fun b' => g (P.xB + b) (P.yB + b' + σ)) -
            avg B (fun b' => g (P.xB + b) (P.yB + b'))|) ≤ avg B (fun _ => 4 * t₂ * M) := by
            refine avg_mono_on fun b _ => ?_
            have := shift_regular P.nonempty P.ω_pos P.ω_le P.regular ht₂ ht₂' hσ
              (fun ν => g (P.xB + b) (P.yB + ν)) (M := M) (fun ν => hg _ _)
            simp only [add_assoc] at this ⊢
            exact this
        _ = 4 * t₂ * M := avg_const' hBne _
    have := abs_sub_le (avg B (fun b => avg B (fun b' => g (P.xB + b + r) (P.yB + b' + σ))))
      (avg B (fun b => avg B (fun b' => g (P.xB + b) (P.yB + b' + σ))))
      (avg B (fun b => avg B (fun b' => g (P.xB + b) (P.yB + b'))))
    linarith
  · have hT : avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ =>
        locW P.H₁ x₀ L r * locW P.H₂ y₀ L σ * a (x₀ + y₀ + (r + σ))) = 0 := by
      have : ∀ x₀ y₀ : ZMod N, locW P.H₁ x₀ L r * locW P.H₂ y₀ L σ * a (x₀ + y₀ + (r + σ)) = 0 := by
        intro x₀ y₀
        simp [locW, hσL]
      simp [this, avg]
    rw [hT, zero_sub, abs_neg, show (if σ ∈ L then (0 : ℝ) else 1) = 1 by simp [hσL]]
    have := mul_nonneg ht₁.le hM
    have := mul_nonneg ht₂.le hM
    linarith


lemma prob_exit {Ω : Finset (ZMod N)} {ω : ℝ} (hΩ : Ω.Nonempty) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hreg : IsRegularBohr Creg N Ω ω) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {x : ZMod N}
    (hx : x ∈ bohrSet N Ω (1 / (Creg * Ω.card) * t * ω)) :
    avg (bohrSet N Ω ω) (fun r => if x - r ∈ bohrSet N Ω ω then (0 : ℝ) else 1) ≤ 4 * t := by
  classical
  have hC : (0 : ℝ) < Creg := by unfold Creg; norm_num
  have h2 := (regular_translation_bound Creg hC N Ω hΩ ω hω0 hω1 hreg).2 t ht0 ht1 x hx
  have hBpos : (0 : ℝ) < (bohrSet N Ω ω).card := BohrRegular.cardR_pos Ω hω0.le
  set L := bohrSet N Ω ω with hL
  have hsum : ∑ r ∈ L, (if x - r ∈ L then (0 : ℝ) else 1) =
      ((L.filter (fun r => x - r ∉ L)).card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : x - r ∈ L <;> simp [h]
  have hsub : L.filter (fun r => x - r ∉ L) ⊆ L \ L.image (· + x) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_sdiff]
    refine ⟨hr.1, fun hmem => hr.2 ?_⟩
    obtain ⟨l, hl, hlr⟩ := Finset.mem_image.1 hmem
    have : x - r = -l := by rw [← hlr]; ring
    rw [this]
    exact BohrRegular.neg_mem_bohrSet Ω hl
  have hcard : ((L.filter (fun r => x - r ∉ L)).card : ℝ) ≤ 4 * t * L.card := by
    have h3 : ((L.filter (fun r => x - r ∉ L)).card : ℝ) ≤ ((L \ L.image (· + x)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h4 : (0 : ℝ) ≤ (((L.image (· + x)) \ L).card : ℝ) := by positivity
    linarith
  unfold avg
  rw [hsum]
  calc (L.card : ℝ)⁻¹ * ((L.filter (fun r => x - r ∉ L)).card : ℝ)
      ≤ (L.card : ℝ)⁻¹ * (4 * t * L.card) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = 4 * t := by field_simp


omit [NeZero N] in
lemma avg5_reorder (X Y L S : Finset (ZMod N))
    (U : ZMod N → ZMod N → ZMod N → ZMod N → ZMod N → ℝ) :
    avg X (fun x₀ => avg Y fun y₀ => avg L fun r => avg S fun s => avg S fun s' =>
      U x₀ y₀ r s s') =
      avg L fun r => avg S fun s => avg S fun s' => avg X fun x₀ => avg Y fun y₀ =>
        U x₀ y₀ r s s' := by
  calc avg X (fun x₀ => avg Y fun y₀ => avg L fun r => avg S fun s => avg S fun s' =>
        U x₀ y₀ r s s')
      = avg X (fun x₀ => avg L fun r => avg Y fun y₀ => avg S fun s => avg S fun s' =>
          U x₀ y₀ r s s') := by
        congr 1; funext x₀; exact avg_comm Y L _
    _ = avg L (fun r => avg X fun x₀ => avg Y fun y₀ => avg S fun s => avg S fun s' =>
          U x₀ y₀ r s s') := avg_comm X L _
    _ = avg L (fun r => avg X fun x₀ => avg S fun s => avg Y fun y₀ => avg S fun s' =>
          U x₀ y₀ r s s') := by
        congr 1; funext r; congr 1; funext x₀; exact avg_comm Y S _
    _ = avg L (fun r => avg S fun s => avg X fun x₀ => avg Y fun y₀ => avg S fun s' =>
          U x₀ y₀ r s s') := by
        congr 1; funext r; exact avg_comm X S _
    _ = avg L (fun r => avg S fun s => avg X fun x₀ => avg S fun s' => avg Y fun y₀ =>
          U x₀ y₀ r s s') := by
        congr 1; funext r; congr 1; funext s; congr 1; funext x₀; exact avg_comm Y S _
    _ = _ := by
        congr 1; funext r; congr 1; funext s; exact avg_comm X S _

omit [NeZero N] in
lemma avg3_sub_const {L S : Finset (ZMod N)} (hS : S.Nonempty) (T : ZMod N → ZMod N → ZMod N → ℝ)
    (I : ℝ) (hL : L.Nonempty) :
    avg L (fun r => avg S fun s => avg S fun s' => T r s s') - I =
      avg L fun r => avg S fun s => avg S fun s' => (T r s s' - I) := by
  have e1 : ∀ r s, avg S (fun s' => T r s s' - I) = avg S (fun s' => T r s s') - I := by
    intro r s; rw [← avg_sub', avg_const' hS]
  have e2 : ∀ r, avg S (fun s => avg S fun s' => (T r s s' - I)) =
      avg S (fun s => avg S fun s' => T r s s') - I := by
    intro r
    simp_rw [e1]
    rw [← avg_sub', avg_const' hS]
  simp_rw [e2]
  rw [← avg_sub', avg_const' hL]

omit [NeZero N] in
lemma abs_avg3_le (L S : Finset (ZMod N)) (D : ZMod N → ZMod N → ZMod N → ℝ) :
    |avg L (fun r => avg S fun s => avg S fun s' => D r s s')| ≤
      avg L fun r => avg S fun s => avg S fun s' => |D r s s'| := by
  refine (abs_avg_le' _ _).trans (avg_mono_on fun r _ => ?_)
  refine (abs_avg_le' _ _).trans (avg_mono_on fun s _ => ?_)
  exact abs_avg_le' _ _

end W56A

open W56A in
/-- Returning to independent samples costs `O(e^b ζ)` in total (paper L1223-L1229; the constant
`10` is unverified and is absorbed by `c₃`). -/
theorem localization_identity (par : Par) (P : CellPair Creg N) {a : ZMod N → ℝ}
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b) {ωL ωS : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) :
    |P.I a - avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ =>
        locI P a (bohrSet N P.Ω ωL) (bohrSet N P.Ω ωS) x₀ y₀)| ≤ 10 * Real.exp par.b * par.ζ := by
  classical
  have hLb := W55B.Measure.dilAt_bounds par P.nonempty hL P.ω_pos
  obtain ⟨hL0, hL1, hLreg⟩ := hLb
  obtain ⟨hS0, -, hSreg⟩ := W55B.Measure.dilAt_bounds par P.nonempty hS hL0
  obtain ⟨sL, ⟨hsL1, hsL2⟩, hωL, -⟩ := hL
  obtain ⟨sS, ⟨hsS1, hsS2⟩, hωS, -⟩ := hS
  obtain ⟨hτ1, hτ0⟩ := W55B.Measure.tau_le P.nonempty
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  have hωp := P.ω_pos
  set τ : ℝ := 1 / (Creg * P.Ω.card) with hτ
  set M : ℝ := 3 * Real.exp par.b with hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (ha 0)
  have hsS0 : 0 < sS := lt_of_lt_of_le (by positivity) hsS1
  have hsL0 : 0 < sL := lt_of_lt_of_le (by positivity) hsL1
  have hsSle : sS ≤ 1 := hsS2.trans (by nlinarith)
  set L := bohrSet N P.Ω ωL with hLdef
  set S := bohrSet N P.Ω ωS with hSdef
  have hLne : L.Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet _ hL0.le⟩
  have hSne : S.Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet _ hS0.le⟩
  have hωLle : ωL ≤ τ * (par.ζ / 500) * P.ω := by
    rw [hωL]
    exact mul_le_mul_of_nonneg_right (by simpa [mul_div_assoc, mul_assoc] using hsL2) hωp.le
  have hωSle : ωS ≤ ωL := by
    rw [hωS]; nlinarith
  have hωSle' : ωS ≤ τ * (par.ζ / 500) * ωL := by
    rw [hωS]
    exact mul_le_mul_of_nonneg_right (by simpa [mul_div_assoc, mul_assoc] using hsS2) hL0.le
  have hωL1 : ωL ≤ 1 := by have := P.ω_le; nlinarith
  -- shift memberships
  have hr : ∀ r ∈ L, r ∈ bohrSet N P.Ω (τ * (par.ζ / 500) * P.ω) :=
    fun r hr => BohrRegular.bohrSet_mono P.Ω hωLle hr
  have hσ : ∀ r ∈ L, ∀ s ∈ S, ∀ s' ∈ S,
      s + s' - r ∈ bohrSet N P.Ω (τ * (3 * par.ζ / 500) * P.ω) := by
    intro r hr s hs s' hs'
    have h1 := bohrSet_add_subset N P.Ω s hs s' hs'
    have h2 := bohrSet_add_subset N P.Ω _ h1 _ (BohrRegular.neg_mem_bohrSet P.Ω hr)
    rw [← sub_eq_add_neg] at h2
    refine BohrRegular.bohrSet_mono P.Ω ?_ h2
    have : τ * (3 * par.ζ / 500) * P.ω = 3 * (τ * (par.ζ / 500) * P.ω) := by ring
    rw [this]
    linarith
  have hx : ∀ s ∈ S, ∀ s' ∈ S, s + s' ∈ bohrSet N P.Ω (τ * (par.ζ / 250) * ωL) := by
    intro s hs s' hs'
    have h1 := bohrSet_add_subset N P.Ω s hs s' hs'
    refine BohrRegular.bohrSet_mono P.Ω ?_ h1
    have : τ * (par.ζ / 250) * ωL = 2 * (τ * (par.ζ / 500) * ωL) := by ring
    rw [this]
    linarith
  -- pointwise bound
  have hpt : ∀ r ∈ L, ∀ s ∈ S, ∀ s' ∈ S,
      |avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ =>
        locW P.H₁ x₀ L r * locW P.H₂ y₀ L (s + s' - r) * a (x₀ + y₀ + (s + s'))) - P.I a| ≤
      (4 * (par.ζ / 500) * M + 4 * (3 * par.ζ / 500) * M) +
        M * (if s + s' - r ∈ L then 0 else 1) := by
    intro r hrL s hs s' hs'
    have := pointwise_abstract P (M := M) ha (t₁ := par.ζ / 500) (t₂ := 3 * par.ζ / 500)
      (by positivity) (by linarith) (by positivity) (by linarith) L hrL (σ := s + s' - r)
      (hr r hrL) (hσ r hrL s hs s' hs')
    rw [show r + (s + s' - r) = s + s' by ring] at this
    linarith
  -- rewrite the localized average
  have hlocI : avg P.cell₁ (fun x₀ => avg P.cell₂ fun y₀ => locI P a L S x₀ y₀) =
      avg L fun r => avg S fun s => avg S fun s' =>
        avg P.cell₁ fun x₀ => avg P.cell₂ fun y₀ =>
          locW P.H₁ x₀ L r * locW P.H₂ y₀ L (s + s' - r) * a (x₀ + y₀ + (s + s')) := by
    unfold locI
    exact avg5_reorder _ _ _ _ _
  rw [hlocI, abs_sub_comm, avg3_sub_const hSne _ _ hLne]
  refine (abs_avg3_le L S _).trans ?_
  -- bound by a constant plus the exit probability
  have hbound : avg L (fun r => avg S fun s => avg S fun s' => |avg P.cell₁ (fun x₀ =>
        avg P.cell₂ fun y₀ => locW P.H₁ x₀ L r * locW P.H₂ y₀ L (s + s' - r) *
          a (x₀ + y₀ + (s + s'))) - P.I a|) ≤
      avg L (fun r => avg S fun s => avg S fun s' =>
        ((4 * (par.ζ / 500) * M + 4 * (3 * par.ζ / 500) * M) +
          M * (if s + s' - r ∈ L then 0 else 1))) := by
    refine avg_mono_on fun r hrL => avg_mono_on fun s hs => avg_mono_on fun s' hs' => ?_
    exact hpt r hrL s hs s' hs'
  refine hbound.trans ?_
  -- evaluate the right side
  have hprob : ∀ s ∈ S, ∀ s' ∈ S,
      avg L (fun r => if s + s' - r ∈ L then (0 : ℝ) else 1) ≤ 4 * (par.ζ / 250) := by
    intro s hs s' hs'
    exact prob_exit P.nonempty hL0 hωL1 hLreg (t := par.ζ / 250)
      (by positivity) (by linarith) (hx s hs s' hs')
  have hreorder : ∀ (J : ZMod N → ZMod N → ZMod N → ℝ),
      avg L (fun r => avg S fun s => avg S fun s' => J r s s') =
        avg S fun s => avg S fun s' => avg L fun r => J r s s' := by
    intro J
    rw [avg_comm L S]
    congr 1; funext s; exact avg_comm L S _
  simp_rw [avg_affine hSne]
  rw [avg_affine hLne]
  rw [hreorder (fun r s s' => if s + s' - r ∈ L then (0 : ℝ) else 1)]
  have hfin : avg S (fun s => avg S fun s' => avg L fun r => if s + s' - r ∈ L then (0 : ℝ) else 1)
      ≤ 4 * (par.ζ / 250) := by
    calc _ ≤ avg S (fun _ => 4 * (par.ζ / 250)) := by
          refine avg_mono_on fun s hs => ?_
          calc avg S (fun s' => avg L fun r => if s + s' - r ∈ L then (0 : ℝ) else 1)
              ≤ avg S (fun _ => 4 * (par.ζ / 250)) :=
                avg_mono_on fun s' hs' => hprob s hs s' hs'
            _ = _ := avg_const' hSne _
      _ = _ := avg_const' hSne _
  have h2 := mul_le_mul_of_nonneg_left hfin hM0
  rw [hM] at h2 ⊢
  have he : 0 ≤ Real.exp par.b := (Real.exp_pos _).le
  nlinarith [mul_nonneg he hζ0.le]

end BasecaseSetup
end MultilinearJumps

end
