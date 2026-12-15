module

public import MultipleRecurrence.Analysis.StartsInstance
public import MultipleRecurrence.Analysis.DescentAll
public import MultipleRecurrence.Analysis.SharedSpace
public import Mathlib.Tactic

/-! # One rank interval of Theorem 8.1

For a pruned family `Q` of edges, the outcome of the descent gives a space `S` of bounded rank and
bounded lists `A(i, u)` of records with `labelSpan Q i u ≤ S ⊔ ∑_{x ∈ A(i,u)} L x` at all heavy
labels (source lines 794–831). -/

@[expose] public section

namespace MultilinearJumps
namespace Propagation

open MultilinearJumps.Descent MultilinearJumps.Progression

open Classical in
theorem interval_space {m : ℕ} (hm : 2 ≤ m) (b : Fin m → ℤ) (hb : Function.Injective b)
    {Ω : Fin m → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)] {d t : ℕ} (hd : 1 ≤ d)
    {q : ℕ} [Fact q.Prime] {R : Type} [Fintype R]
    (h : (i : Fin m) → Ω i → ZMod q → ℝ) (hh0 : ∀ i u y, 0 ≤ h i u y)
    (hh1 : ∀ i y, ∑ u, h i u y = 1) (π : R → ℝ) (hπ0 : ∀ e, 0 ≤ π e)
    (T : R → (i : Fin m) → Ω i) (L : R → Submodule ℝ (Amb Ω d)) {D : ℝ} (hD : 0 < D)
    (hb1 : ∀ τ : (i : Fin m) → Ω i,
      ∑ e ∈ Finset.univ.filter (fun e ↦ T e = τ), π e ≤
        D * ∑ x : ZMod q, ∑ n : ZMod q, (q : ℝ)⁻¹ ^ 2 * ∏ i, h i (τ i) (x + (b i : ZMod q) * n))
    {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (Q : Finset (R × ZMod q × ZMod q))
    (hpl : ∀ (i : Fin m) (u : Ω i) (W : Submodule ℝ (Amb Ω d)), W < labelSpan b T L Q i u →
      γ * ((q : ℝ)⁻¹ * ∑ y, h i u y) ≤
        ∑ en ∈ Q.filter (fun en ↦ (Sum.inl ⟨i, u⟩ : Vertex Ω q) ∈ meets b T en ∧
          ¬ dir L en (Sum.inl ⟨i, u⟩) ≤ W), edgeMass b h π T en)
    (ht : 4 * ((∑ i, Fintype.card (Ω i) : ℕ) : ℝ) * d ^ 2 /
      (2 ^ t * (γ * τ / (d * D)) ^ 2) < 1)
    {Lv J Rt : ℕ} (hLv : 1 + ⌈2 * ((m : ℝ) - 1) * Real.log (2 + t)⌉₊ ≤ Lv)
    (hout : ∀ (Y : ZMod q) (Z : Fin t → ZMod q) (mk0 : (Fin t → Fin 2) → (a : Fin m) → Ω a),
      ∃ (Zaux : Fin (Lv * J * 2) → ZMod q) (mark : FormalVec t (Lv * J * 2) → (a : Fin m) → Ω a)
        (trials : FormalVec t (Lv * J * 2) → Fin m →
          Finset (R × Finset (FormalVec t (Lv * J * 2) × Fin m))),
        (∀ c₀ a, mark (start c₀) a = mk0 c₀ a) ∧
        (∀ c i, (trials c i).card ≤ d) ∧
        (∀ c i, ∀ a ∈ trials c i, ∃ en ∈ Q, en.1 = a.1) ∧
        (∀ c₀ i₀ p i c, IsDesc b Lv J Rt c₀ i₀ p i c → ¬ IsTerminal (m := m) c →
          ∀ a ∈ trials c i, ∀ ch ∈ a.2, IsDesc b Lv J Rt c₀ i₀ (p ++ [ch.2]) ch.2 ch.1) ∧
        (∀ c₀ i₀ p i c, IsDesc b Lv J Rt c₀ i₀ p i c → ¬ IsTerminal (m := m) c →
          siteSpan b T L Q i (site q c Y Z Zaux) (mark c i) ≤
            ⨆ a ∈ trials c i, (L a.1 ⊔ ⨆ ch ∈ a.2,
              siteSpan b T L Q ch.2 (site q ch.1 Y Z Zaux) (mark ch.1 ch.2)))) :
    ∃ (S : Submodule ℝ (Amb Ω d)) (A : (i : Fin m) → Ω i → Finset R),
      Module.finrank ℝ S ≤ d * m * ((1 + t * (valSet b Rt Lv).card) ^ (2 * (m - 1)) *
        (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1))) ∧
      ∀ i u, (A i u).card ≤ d * d * m * ((m + 1) ^ Lv *
          (1 + Lv * J * 2 * (valSet b Rt Lv).card) ^ (3 * (m - 1))) ∧
        (∀ x ∈ A i u, ∃ en ∈ Q, en.1 = x) ∧
        (τ ≤ (q : ℝ)⁻¹ * ∑ y, h i u y → labelSpan b T L Q i u ≤ S ⊔ ⨆ x ∈ A i u, L x) := by
  obtain ⟨Y, Z, mk0, hst⟩ := exists_starts b hd h hh0 hh1 π hπ0 T L hD hb1 hγ hτ Q hpl ht
  obtain ⟨Zaux, mark, trials, hmk, hcard, hQ, hchild, hstep⟩ := hout Y Z mk0
  choose! st hst1 hst2 hst3 using hst
  obtain ⟨S, A, hS, hA⟩ := shared_space_of_outcome b hb hm hLv L mark
    (fun c a => siteSpan b T L Q a (site q c Y Z Zaux) (mark c a))
    (fun c a => Starts.siteSpan_le_blockE b T L Q a _ _) trials hcard hchild hstep
    (fun i u => if τ ≤ (q : ℝ)⁻¹ * ∑ y, h i u y then st i u else ∅)
    (fun i u => by
      by_cases hρ : τ ≤ (q : ℝ)⁻¹ * ∑ y, h i u y
      · simp only [hρ, ite_true]; exact hst1 i u hρ
      · simp [hρ])
    (fun i u => if τ ≤ (q : ℝ)⁻¹ * ∑ y, h i u y then labelSpan b T L Q i u else ⊥)
    (fun i u => by
      by_cases hρ : τ ≤ (q : ℝ)⁻¹ * ∑ y, h i u y
      · simp only [hρ, ite_true]
        refine (hst3 i u hρ).trans (iSup₂_mono fun c hc => le_of_eq ?_)
        simp only [site_start, hmk, hst2 i u hρ c hc]
      · simp [hρ])
  refine ⟨S, A, hS, fun i u => ⟨(hA i u).1, fun x hx => ?_, fun hρ => ?_⟩⟩
  · obtain ⟨c, i', a, ha, rfl⟩ := (hA i u).2.1 x hx
    exact hQ c i' a ha
  · have := (hA i u).2.2
    simpa only [hρ, ite_true] using this
end Propagation
end MultilinearJumps

end
