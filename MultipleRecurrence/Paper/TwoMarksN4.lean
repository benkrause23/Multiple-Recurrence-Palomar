module

public import MultipleRecurrence.Paper.TwoMarksMesh
public import MultipleRecurrence.Paper.TwoMarksCount
public import MultipleRecurrence.Tests.Basic
public import MultipleRecurrence.Tests.Products

/-! # Lemma `twomarks`: records of one tuple are polynomially many

Paper `sources/Multilinear_Jumps_Standalone.tex`, proof of Lemma `twomarks` (lines 877-896):
a large mean
of the oscillation gives a record of Property N4, and the records of one tuple are separated. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct

namespace MultilinearJumps

namespace TwoMarksProof


/-- The body of Property N4 for a fixed exponent. -/
def SepBody (s m : ℕ) (S : Finset (Fin m → ℤ)) (C : ℕ) : Prop :=
  ∀ (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] (p : ℝ), 2 ≤ p →
    ∀ ψ : (i : Fin m) → Ω i → ℤ → ℝ, (∀ i u, ψ i u ∈ Nils s p) →
    ∀ H : ℕ, 0 < H → ∀ (a : ℤ) (N : ℕ), H ≤ N →
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (2 + p) ^ C ∧
    ∃ L : LabelTuple Ω → ℕ → Submodule ℝ ((Σ i, Ω i) → Fin d → ℝ),
      (∀ τ k, L τ k ≤ tupleCoordinates d τ) ∧
      ∀ (M : ℕ) (τ : LabelTuple Ω) (k : ℕ) (τs : Fin M → LabelTuple Ω) (ks : Fin M → ℕ),
        IsRecord S ψ p H a N τ k → (∀ j, IsRecord S ψ p H a N (τs j) (ks j)) →
        (2 + p + M) ^ C ≤ (k : ℝ) → (∀ j, (k : ℝ) + (2 + p + M) ^ C ≤ ks j) →
        ¬ L τ k ≤ ⨆ j, L (τs j) (ks j)

theorem sepStatement_iff (s m : ℕ) (S : Finset (Fin m → ℤ)) :
    SeparationStatement s m S ↔ ∃ C, SepBody s m S C := Iff.rfl

/-- The bound for the number of records of one tuple at one level. -/
noncomputable def nbound (C4 m : ℕ) (p : ℝ) : ℝ :=
  ((⌈(2 + p + m * (2 + p) ^ C4) ^ C4⌉₊ : ℝ) + 1) * (m * (2 + p) ^ C4 + 1)

theorem nbound_polyB (C4 m : ℕ) :
    PolyB (fun p : {p : ℝ // 0 ≤ p} => 2 + p.1) (fun p => nbound C4 m p.1) := by
  have hX : ∀ p : {p : ℝ // 0 ≤ p}, (2 : ℝ) ≤ 2 + p.1 := fun p => by linarith [p.2]
  have hb : PolyB (fun p : {p : ℝ // 0 ≤ p} => 2 + p.1) (fun p => 2 + p.1) := PolyB.base
  have hc : ∀ c : ℝ, PolyB (fun p : {p : ℝ // 0 ≤ p} => 2 + p.1) (fun _ => c) :=
    fun c => PolyB.const hX c
  have h1 : PolyB (fun p : {p : ℝ // 0 ≤ p} => 2 + p.1) (fun p => (2 + p.1) ^ C4) :=
    hb.pow (fun p => by linarith [p.2]) C4
  have h2 : PolyB (fun p : {p : ℝ // 0 ≤ p} => 2 + p.1) (fun p => m * (2 + p.1) ^ C4) :=
    (hc m).mul (fun p => by linarith [hX p]) h1 (fun p => by have := p.2; positivity)
  have h3 : PolyB (fun p : {p : ℝ // 0 ≤ p} => 2 + p.1)
      (fun p => (2 + p.1 + m * (2 + p.1) ^ C4) ^ C4) :=
    (hb.add hX h2).pow (fun p => by have := p.2; positivity) C4
  have h4 := ((h3.ceil hX (fun p => by have := p.2; positivity)).add hX (hc 1))
  have h5 := h2.add hX (hc 1)
  exact h4.mul (fun p => by linarith [hX p]) h5 (fun p => by have := p.2; positivity)


theorem exp_neg_ten_le (m : ℕ) : Real.exp (-((m : ℝ) + 10)) * 2627 * ((m : ℝ) + 1) ≤ 1 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h10 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
    have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) h1 10
  have hm : (m : ℝ) + 1 ≤ Real.exp m := Real.add_one_le_exp _
  have h2 : Real.exp (-((m : ℝ) + 10)) = (Real.exp m * Real.exp 10)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
  rw [h2]
  have hpos : 0 < Real.exp m * Real.exp 10 := by positivity
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_one hpos]
  have h3 : (2.7 : ℝ) ^ 10 ≥ 2627 := by norm_num
  nlinarith [Real.exp_pos m, Real.exp_pos 10]

theorem card_slopeLists_le {m : ℕ} (b : Fin m → ℤ) : (slopeLists b).card ≤ m + 1 := by
  unfold slopeLists
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
    (f := fun i => fun j => b j - b i)
  simp at this
  omega

/-- A large mean of the normalized oscillation gives a record of Property N4. -/
theorem isRecord_of_mean {m : ℕ} (b : Fin m → ℤ) {Ω : Fin m → Type}
    (ψ : (i : Fin m) → Ω i → ℤ → ℝ) {p0 : ℝ} (hp0 : 0 ≤ p0) (h0 : ∀ i u y, 0 ≤ ψ i u y)
    (h1 : ∀ i u y, ψ i u y ≤ 1) (R : ℕ) (a : ℤ) (N : ℕ) (hNpos : 0 < N) (τ : LabelTuple Ω)
    (hτ : ∃ i, (τ i).isSome) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (k : ℕ)
    (hk : Real.exp (-ℓ) ≤ (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico a (a + N),
      scaleOsc (slopeLists b) ψ (2 ^ R) τ k y) :
    IsRecord (slopeLists b) ψ (p0 + 4 * ℓ + m + 10) (2 ^ R) a N τ k := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hSpos : 0 < (slopeLists b).card :=
    Finset.card_pos.2 ⟨b, Finset.mem_insert_self _ _⟩
  have hεpos : 0 < Real.exp (-ℓ) := Real.exp_pos _
  have hε1 : Real.exp (-ℓ) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  obtain ⟨c, hc, U, hU, W, hW, hmean⟩ := exists_record_of_mean (slopeLists b) ψ h0 h1
    (2 ^ R) k τ a N hNpos hεpos hε1 hk
  refine ⟨hτ, c, hc, U, hU, W, hW, le_trans ?_ hmean⟩
  have hSR : (0 : ℝ) < (slopeLists b).card := by exact_mod_cast hSpos
  have hSR1 : ((slopeLists b).card : ℝ) ≤ m + 1 := by exact_mod_cast card_slopeLists_le b
  have hexp : Real.exp (-(p0 + 4 * ℓ + m + 10)) =
      Real.exp (-ℓ) ^ 4 * Real.exp (-(p0 + m + 10)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp, le_div_iff₀ hSR]
  have h4 : 0 < Real.exp (-ℓ) ^ 4 := by positivity
  have hq := exp_neg_ten_le m
  have hq2 : Real.exp (-(p0 + m + 10)) ≤ Real.exp (-((m : ℝ) + 10)) :=
    Real.exp_le_exp.2 (by linarith)
  have hq3 : Real.exp (-(p0 + m + 10)) * ((slopeLists b).card : ℝ) ≤ 16 / (25 * 1681) := by
    have : Real.exp (-(p0 + m + 10)) * ((slopeLists b).card : ℝ) ≤
        Real.exp (-((m : ℝ) + 10)) * ((m : ℝ) + 1) :=
      mul_le_mul hq2 hSR1 hSR.le (Real.exp_pos _).le
    have h5 : Real.exp (-((m : ℝ) + 10)) * ((m : ℝ) + 1) ≤ 1 / 2627 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    refine this.trans (h5.trans ?_)
    norm_num
  calc Real.exp (-ℓ) ^ 4 * Real.exp (-(p0 + m + 10)) * ((slopeLists b).card : ℝ)
      = Real.exp (-ℓ) ^ 4 * (Real.exp (-(p0 + m + 10)) * ((slopeLists b).card : ℝ)) := by ring
    _ ≤ Real.exp (-ℓ) ^ 4 * (16 / (25 * 1681)) := mul_le_mul_of_nonneg_left hq3 h4.le
    _ = _ := by ring

theorem count_marks_le {m C4 : ℕ} (b : Fin m → ℤ) (hS : SepBody (m - 1) m (slopeLists b) C4)
    {Ω : Fin m → Type} [∀ i, Finite (Ω i)] (ψ : (i : Fin m) → Ω i → ℤ → ℝ) {p0 : ℝ}
    (hp0 : 0 ≤ p0) (hψ : ∀ i u, ψ i u ∈ Nils (m - 1) p0) (h0 : ∀ i u y, 0 ≤ ψ i u y)
    (h1 : ∀ i u y, ψ i u y ≤ 1) (R : ℕ) (a : ℤ) (N : ℕ) (hN : 2 ^ R ≤ N) (τ : LabelTuple Ω)
    (hτ : ∃ i, (τ i).isSome) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (((Finset.range (R + 1)).filter (fun k => Real.exp (-ℓ) ≤
      (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico a (a + N),
        scaleOsc (slopeLists b) ψ (2 ^ R) τ k y)).card : ℝ) ≤
      nbound C4 m (p0 + 4 * ℓ + m + 10) := by
  set p : ℝ := p0 + 4 * ℓ + m + 10 with hpdef
  have : ∀ i, Fintype (Ω i) := fun i => Fintype.ofFinite _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp : 2 ≤ p := by rw [hpdef]; linarith
  have hψ' : ∀ i u, ψ i u ∈ Nils (m - 1) p := fun i u =>
    Nils.mono (hψ i u) le_rfl (by rw [hpdef]; linarith)
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨d, hd1, hdle, L, hL, hsep⟩ := hS Ω p hp ψ hψ' (2 ^ R) (by positivity) a N hN
  set K := (Finset.range (R + 1)).filter (fun k => Real.exp (-ℓ) ≤
      (N : ℝ)⁻¹ * ∑ y ∈ Finset.Ico a (a + N), scaleOsc (slopeLists b) ψ (2 ^ R) τ k y) with hK
  have hrec : ∀ k ∈ K, IsRecord (slopeLists b) ψ p (2 ^ R) a N τ k := fun k hk =>
    isRecord_of_mean b ψ hp0 h0 h1 R a N hNpos τ hτ hℓ k (Finset.mem_filter.1 hk).2
  have hsep' : ∀ (M : ℕ) (k : ℕ) (ks : Fin M → ℕ), k ∈ K → (∀ j, ks j ∈ K) →
      (2 + p + M) ^ C4 ≤ (k : ℝ) → (∀ j, (k : ℝ) + (2 + p + M) ^ C4 ≤ ks j) →
      ¬ L τ k ≤ ⨆ j, L τ (ks j) :=
    fun M k ks hk hks h1 h2 =>
      hsep M τ k (fun _ => τ) ks (hrec k hk) (fun j => hrec _ (hks j)) h1 h2
  have hcount := records_card_le C4 p (by linarith) d L hL τ K hsep'
  have hmd : ((m * d : ℕ) : ℝ) ≤ m * (2 + p) ^ C4 := by
    push_cast
    exact mul_le_mul_of_nonneg_left hdle hm0
  have hceil : ⌈(2 + p + ((m * d : ℕ) : ℝ)) ^ C4⌉₊ ≤ ⌈(2 + p + m * (2 + p) ^ C4) ^ C4⌉₊ := by
    refine Nat.ceil_mono ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith) C4
  have hc1 : (K.card : ℝ) ≤ ((⌈(2 + p + ((m * d : ℕ) : ℝ)) ^ C4⌉₊ + 1 : ℕ) : ℝ) *
      (((m * d : ℕ) : ℝ) + 1) := by exact_mod_cast hcount
  unfold nbound
  refine hc1.trans ?_
  have : ((⌈(2 + p + ((m * d : ℕ) : ℝ)) ^ C4⌉₊ + 1 : ℕ) : ℝ) ≤
      ((⌈(2 + p + m * (2 + p) ^ C4) ^ C4⌉₊ : ℝ) + 1) := by
    rw [Nat.cast_add, Nat.cast_one]
    have : (⌈(2 + p + ((m * d : ℕ) : ℝ)) ^ C4⌉₊ : ℝ) ≤ ⌈(2 + p + m * (2 + p) ^ C4) ^ C4⌉₊ := by
      exact_mod_cast hceil
    linarith
  exact mul_le_mul this (by linarith) (by positivity) (by positivity)


end TwoMarksProof

end MultilinearJumps

end
