module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MultipleRecurrence.Basecase.Local
public import MultipleRecurrence.Basecase.Localization
public import MultipleRecurrence.Basecase.Drop
public import MultipleRecurrence.Analysis.LocalizePotential

/-! # The returning round

`return_round` and `return_potential_le` (paper L1227-L1232, L1300-L1308). The children are indexed
by `(r, s, s') ∈ L × S × S`, with cells `x₀ + r + C`, `y₀ + (s + s' - r) + C` and the localized
weights restricted to them. The integral is preserved up to `O(e^b ζ)` by two applications of the
regular-translation bound (`W56A.shift_regular`), the potential is bounded by
`expect_rpow_quarter_le`, and the measures average to `δ_{x₀+y₀} * ν * m_{C⁺} * m_{C⁺}`.
Helpers live in `MultilinearJumps.BasecaseSetup.W59A`. -/

@[expose] public section

open scoped TensorProduct

namespace MultilinearJumps
namespace BasecaseSetup
variable {N : ℕ} [NeZero N]
namespace W59A
open W56A

omit [NeZero N] in
lemma avg_congr_on {S : Finset (ZMod N)} {F G : ZMod N → ℝ} (h : ∀ x ∈ S, F x = G x) :
    avg S F = avg S G := by
  unfold avg
  rw [Finset.sum_congr rfl h]

omit [NeZero N] in
lemma sum_trip (L S : Finset (ZMod N)) (f : ZMod N → ZMod N → ZMod N → ℝ) :
    ∑ ν : ↥L × ↥S × ↥S, ((L.card : ℝ)⁻¹ * ((S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹)) *
        f ν.1 ν.2.1 ν.2.2 =
      avg L (fun r => avg S fun s => avg S fun s' => f r s s') := by
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h3 : ∀ x y, ∑ z : ↥S, f x y z = ∑ z ∈ S, f x y z := fun x y => Finset.sum_coe_sort S (f x y)
  have h2 : ∀ x, ∑ y : ↥S, ∑ z ∈ S, f x y z = ∑ y ∈ S, ∑ z ∈ S, f x y z :=
    fun x => Finset.sum_coe_sort S (fun y => ∑ z ∈ S, f x y z)
  simp only [h3, h2]
  rw [Finset.sum_coe_sort L (fun x => ∑ y ∈ S, ∑ z ∈ S, f x y z)]
  unfold avg
  simp_rw [← Finset.mul_sum]
  ring

omit [NeZero N] in
lemma sum_trip' (L S : Finset (ZMod N)) (f : ZMod N → ZMod N → ZMod N → ℝ) :
    avg L (fun r => avg S fun s => avg S fun s' => f r s s') =
      ∑ i ∈ L ×ˢ (S ×ˢ S), ((L.card : ℝ)⁻¹ * ((S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹)) *
        f i.1 i.2.1 i.2.2 := by
  rw [← Finset.mul_sum, Finset.sum_product]
  simp_rw [Finset.sum_product]
  unfold avg
  simp_rw [← Finset.mul_sum]
  ring

open Classical in
/-- The weight of a returning child: the localized weight restricted to the cell `c + C`. -/
noncomputable def cw (H : ZMod N → ℝ) (x₀ : ZMod N) (L : Finset (ZMod N)) (Ω' : Finset (ZMod N))
    (ω' : ℝ) (c : ZMod N) : ZMod N → ℝ :=
  fun x => if x ∈ cell Ω' ω' c then locW H x₀ L (x - x₀) else 0

lemma cw_apply (H : ZMod N → ℝ) (x₀ : ZMod N) (L Ω' : Finset (ZMod N)) (ω' : ℝ) (r : ZMod N)
    {t : ZMod N} (ht : t ∈ bohrSet N Ω' ω') :
    cw H x₀ L Ω' ω' (x₀ + r) (x₀ + r + t) = locW H x₀ L (r + t) := by
  have hmem : x₀ + r + t ∈ cell Ω' ω' (x₀ + r) := Finset.mem_image.2 ⟨t, ht, rfl⟩
  unfold cw
  simp only [hmem, ite_true]
  congr 1; ring

lemma cw_mem {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (x₀ : ZMod N) (L Ω' : Finset (ZMod N))
    (ω' : ℝ) (c x : ZMod N) : 0 ≤ cw H x₀ L Ω' ω' c x ∧ cw H x₀ L Ω' ω' c x ≤ 1 := by
  unfold cw
  split_ifs
  · exact ⟨W58B.locW_nonneg (fun x => (hH x).1) _ _ _, W58B.locW_le_one hH _ _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The child pair of the returning round at `(r, ρ)`: cells `x₀ + r + C`, `y₀ + ρ + C`. -/
noncomputable def retPair (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ}
    (hne : Ω'.Nonempty) (h0 : 0 < ω') (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω')
    (L : Finset (ZMod N)) (x₀ y₀ r ρ : ZMod N) : CellPair Creg N where
  C_pos := P.C_pos
  Ω := Ω'
  ω := ω'
  xB := x₀ + r
  yB := y₀ + ρ
  H₁ := cw P.H₁ x₀ L Ω' ω' (x₀ + r)
  H₂ := cw P.H₂ y₀ L Ω' ω' (y₀ + ρ)
  nonempty := hne
  ω_pos := h0
  ω_le := h1
  regular := hreg
  H₁_mem := cw_mem P.H₁_mem x₀ L Ω' ω' _
  H₂_mem := cw_mem P.H₂_mem y₀ L Ω' ω' _
  H₁_supp := fun x hx => by unfold cw; simp [hx]
  H₂_supp := fun x hx => by unfold cw; simp [hx]

section child
variable (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ} (hne : Ω'.Nonempty) (h0 : 0 < ω')
  (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω') (L : Finset (ZMod N)) (x₀ y₀ r ρ : ZMod N)

lemma retPair_I (a : ZMod N → ℝ) :
    (retPair P hne h0 h1 hreg L x₀ y₀ r ρ).I a =
      avg (bohrSet N Ω' ω') (fun t => avg (bohrSet N Ω' ω') fun t' =>
        locW P.H₁ x₀ L (r + t) * locW P.H₂ y₀ L (ρ + t') *
          a (x₀ + y₀ + (r + ρ + (t + t')))) := by
  unfold CellPair.I CellPair.cell₁ CellPair.cell₂
  change avg (cell Ω' ω' (x₀ + r)) (fun x => avg (cell Ω' ω' (y₀ + ρ)) fun y =>
    cw P.H₁ x₀ L Ω' ω' (x₀ + r) x * cw P.H₂ y₀ L Ω' ω' (y₀ + ρ) y * a (x + y)) = _
  rw [W58B.avg_cell]
  refine avg_congr_on fun t ht => ?_
  rw [W58B.avg_cell]
  refine avg_congr_on fun t' ht' => ?_
  rw [cw_apply _ _ _ _ _ _ ht, cw_apply _ _ _ _ _ _ ht']
  congr 2; ring

lemma retPair_u : (retPair P hne h0 h1 hreg L x₀ y₀ r ρ).u =
    smoothW P.H₁ x₀ L (bohrSet N Ω' ω') r := by
  unfold CellPair.u CellPair.cell₁ smoothW
  change avg (cell Ω' ω' (x₀ + r)) (cw P.H₁ x₀ L Ω' ω' (x₀ + r)) = _
  rw [W58B.avg_cell]
  exact avg_congr_on fun t ht => cw_apply _ _ _ _ _ _ ht

lemma retPair_v : (retPair P hne h0 h1 hreg L x₀ y₀ r ρ).v =
    smoothW P.H₂ y₀ L (bohrSet N Ω' ω') ρ := by
  unfold CellPair.v CellPair.cell₂ smoothW
  change avg (cell Ω' ω' (y₀ + ρ)) (cw P.H₂ y₀ L Ω' ω' (y₀ + ρ)) = _
  rw [W58B.avg_cell]
  exact avg_congr_on fun t ht => cw_apply _ _ _ _ _ _ ht

lemma retPair_Lam (z : ZMod N) : (retPair P hne h0 h1 hreg L x₀ y₀ r ρ).Lam z =
    conv (conv (pointMass (x₀ + r + (y₀ + ρ))) (unifMeas (bohrPlus Creg Ω' ω')))
      (unifMeas (bohrPlus Creg Ω' ω')) z := rfl

end child

lemma abs_avg_le_of {A : Finset (ZMod N)} (hA : A.Nonempty) {F : ZMod N → ℝ} {c : ℝ}
    (h : ∀ a ∈ A, |F a| ≤ c) : |avg A F| ≤ c :=
  (abs_avg_le' A F).trans (W58B.avg_le_const hA h)

lemma abs_avg2_sub_le {A B : Finset (ZMod N)} (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : ZMod N → ZMod N → ℝ} {c : ℝ} (h : ∀ a ∈ A, ∀ b ∈ B, |F a b - G a b| ≤ c) :
    |avg A (fun a => avg B fun b => F a b) - avg A (fun a => avg B fun b => G a b)| ≤ c := by
  have e : avg A (fun a => avg B (F a)) - avg A (fun a => avg B (G a)) =
      avg A (fun a => avg B (fun b => F a b - G a b)) := by
    rw [avg_sub']
    congr 1; funext a; rw [avg_sub']
  rw [e]
  exact abs_avg_le_of hA fun a ha => abs_avg_le_of hB fun b hb => h a ha b hb

omit [NeZero N] in
lemma avg_swap2 (A C : Finset (ZMod N)) (U : ZMod N → ZMod N → ZMod N → ℝ) :
    avg A (fun a => avg C fun t => avg C fun t' => U a t t') =
      avg C (fun t => avg C fun t' => avg A fun a => U a t t') := by
  rw [avg_comm A C]
  congr 1; funext t
  exact avg_comm A C _

omit [NeZero N] in
lemma avg_rot (L S : Finset (ZMod N)) (V : ZMod N → ZMod N → ZMod N → ℝ) :
    avg L (fun r => avg S fun s => avg S fun s' => V r s s') =
      avg S (fun s => avg S fun s' => avg L fun r => V r s s') := by
  rw [avg_comm L S]
  congr 1; funext s
  exact avg_comm L S _

omit [NeZero N] in
lemma reorder5 (L S C : Finset (ZMod N)) (U : ZMod N → ZMod N → ZMod N → ZMod N → ZMod N → ℝ) :
    avg L (fun r => avg S fun s => avg S fun s' => avg C fun t => avg C fun t' => U r s s' t t') =
      avg C (fun t => avg C fun t' => avg S fun s => avg S fun s' => avg L fun r =>
        U r s s' t t') := by
  rw [avg_rot L S (fun r s s' => avg C fun t => avg C fun t' => U r s s' t t')]
  have e1 : ∀ s s', avg L (fun r => avg C fun t => avg C fun t' => U r s s' t t') =
      avg C (fun t => avg C fun t' => avg L fun r => U r s s' t t') := fun s s' => avg_swap2 L C _
  simp_rw [e1]
  have e2 : ∀ s, avg S (fun s' => avg C fun t => avg C fun t' => avg L fun r => U r s s' t t') =
      avg C (fun t => avg C fun t' => avg S fun s' => avg L fun r => U r s s' t t') :=
    fun s => avg_swap2 S C (fun s' t t' => avg L fun r => U r s s' t t')
  simp_rw [e2]
  exact avg_swap2 S C (fun s t t' => avg S fun s' => avg L fun r => U r s s' t t')

omit [NeZero N] in
lemma avg_mem_le_bound {A : Finset (ZMod N)} (hA : A.Nonempty) {F : ZMod N → ℝ} {M : ℝ}
    (h : ∀ x, |F x| ≤ M) : |avg A F| ≤ M := abs_avg_le_bound hA h

/-- Shifting `r` by `t` and `s'` by `t + t'` changes the double average by `O(ζ M)`. -/
lemma shift_pair (par : Par) {Ω : Finset (ZMod N)} (hΩ : Ω.Nonempty) {ωL ωS : ℝ} (hL0 : 0 < ωL)
    (hL1 : ωL ≤ 1) (hLreg : IsRegularBohr Creg N Ω ωL) (hS0 : 0 < ωS) (hS1 : ωS ≤ 1)
    (hSreg : IsRegularBohr Creg N Ω ωS) {M : ℝ} (h1 h2 A : ZMod N → ℝ)
    (hh1 : ∀ x, 0 ≤ h1 x ∧ h1 x ≤ 1) (hh2 : ∀ x, 0 ≤ h2 x ∧ h2 x ≤ 1) (hA : ∀ m, |A m| ≤ M)
    {t t' : ZMod N} (ht : t ∈ bohrSet N Ω (1 / (Creg * Ω.card) * (par.ζ / 100) * ωL))
    (he : t + t' ∈ bohrSet N Ω (1 / (Creg * Ω.card) * (par.ζ / 50) * ωS)) :
    |avg (bohrSet N Ω ωS) (fun s => avg (bohrSet N Ω ωS) fun s' =>
        avg (bohrSet N Ω ωL) fun r => h1 (r + t) * h2 (s + s' - r + t') * A (s + s' + (t + t'))) -
      avg (bohrSet N Ω ωS) (fun s => avg (bohrSet N Ω ωS) fun s' =>
        avg (bohrSet N Ω ωL) fun r => h1 r * h2 (s + s' - r) * A (s + s'))| ≤
      4 * (par.ζ / 100) * M + 4 * (par.ζ / 50) * M := by
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  have hLne : (bohrSet N Ω ωL).Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet _ hL0.le⟩
  have hSne : (bohrSet N Ω ωS).Nonempty := ⟨0, BohrRegular.zero_mem_bohrSet _ hS0.le⟩
  set hh : ZMod N → ℝ := fun m => avg (bohrSet N Ω ωL) fun r => h1 r * h2 (m - r) * A m with hhdef
  have hbd : ∀ m x, |h1 x * h2 (m - x) * A m| ≤ M := by
    intro m x
    rw [abs_mul, abs_mul, abs_of_nonneg (hh1 x).1, abs_of_nonneg (hh2 _).1]
    have := hA m
    have := (hh1 x).2
    have := (hh2 (m - x)).2
    have := (hh1 x).1
    have := (hh2 (m - x)).1
    calc h1 x * h2 (m - x) * |A m| ≤ 1 * 1 * M := by gcongr
      _ = M := by ring
  have hhb : ∀ m, |hh m| ≤ M := fun m => abs_avg_le_bound hLne fun x => hbd m x
  have step1 : ∀ s s', |avg (bohrSet N Ω ωL) (fun r => h1 (r + t) * h2 (s + s' - r + t') *
      A (s + s' + (t + t'))) - hh (s + s' + (t + t'))| ≤ 4 * (par.ζ / 100) * M := by
    intro s s'
    have := shift_regular hΩ hL0 hL1 hLreg (t := par.ζ / 100) (by positivity) (by linarith) ht
      (fun ν => h1 ν * h2 (s + s' + (t + t') - ν) * A (s + s' + (t + t'))) (M := M)
      (fun ν => hbd _ ν)
    have e : (fun ν => h1 (ν + t) * h2 (s + s' + (t + t') - (ν + t)) * A (s + s' + (t + t'))) =
        fun r => h1 (r + t) * h2 (s + s' - r + t') * A (s + s' + (t + t')) := by
      funext r; rw [show s + s' + (t + t') - (r + t) = s + s' - r + t' by ring]
    simpa only [e] using this
  have step2 : ∀ s, |avg (bohrSet N Ω ωS) (fun s' => hh (s + s' + (t + t'))) -
      avg (bohrSet N Ω ωS) (fun s' => hh (s + s'))| ≤ 4 * (par.ζ / 50) * M := by
    intro s
    have := shift_regular hΩ hS0 hS1 hSreg (t := par.ζ / 50) (by positivity) (by linarith) he
      (fun y => hh (s + y)) (M := M) (fun y => hhb _)
    have e : (fun ν => hh (s + (ν + (t + t')))) = fun s' => hh (s + s' + (t + t')) := by
      funext ν; congr 1; ring
    simpa only [e] using this
  have c1 := abs_avg2_sub_le (A := bohrSet N Ω ωS) (B := bohrSet N Ω ωS) hSne hSne
    (F := fun s s' => avg (bohrSet N Ω ωL) fun r => h1 (r + t) * h2 (s + s' - r + t') *
      A (s + s' + (t + t'))) (G := fun s s' => hh (s + s' + (t + t'))) (c := 4 * (par.ζ / 100) * M)
    fun s _ s' _ => step1 s s'
  have c2 : |avg (bohrSet N Ω ωS) (fun s => avg (bohrSet N Ω ωS) fun s' => hh (s + s' + (t + t'))) -
      avg (bohrSet N Ω ωS) (fun s => avg (bohrSet N Ω ωS) fun s' => hh (s + s'))| ≤
      4 * (par.ζ / 50) * M := by
    rw [avg_sub']
    exact abs_avg_le_of hSne fun s _ => step2 s
  have := abs_sub_le
    (avg (bohrSet N Ω ωS) (fun s => avg (bohrSet N Ω ωS) fun s' =>
      avg (bohrSet N Ω ωL) fun r => h1 (r + t) * h2 (s + s' - r + t') * A (s + s' + (t + t'))))
    (avg (bohrSet N Ω ωS) (fun s => avg (bohrSet N Ω ωS) fun s' => hh (s + s' + (t + t'))))
    (avg (bohrSet N Ω ωS) (fun s => avg (bohrSet N Ω ωS) fun s' => hh (s + s')))
  linarith

lemma bohr_ne (Ω : Finset (ZMod N)) {ω : ℝ} (h : 0 ≤ ω) : (bohrSet N Ω ω).Nonempty :=
  ⟨0, BohrRegular.zero_mem_bohrSet _ h⟩

lemma conv_conv_avg2 (S : Finset (ZMod N)) (G : ZMod N → ZMod N → ZMod N → ℝ) (H : ZMod N → ℝ)
    (z : ZMod N) :
    conv (conv (fun x => avg S fun s => avg S fun s' => G s s' x) H) H z =
      avg S fun s => avg S fun s' => conv (conv (G s s') H) H z := by
  have e : conv (fun x => avg S fun s => avg S fun s' => G s s' x) H =
      fun w => avg S fun s => avg S fun s' => conv (G s s') H w := by
    funext w
    rw [W55B.Measure.conv_avg_left]
    congr 1; funext s
    rw [W55B.Measure.conv_avg_left]
  rw [e, W55B.Measure.conv_avg_left]
  congr 1; funext s
  rw [W55B.Measure.conv_avg_left]

/-- The round of returns: children `(r, s, s') ∈ L × S × S` with cells `x₀ + r + C`,
`y₀ + (s + s' - r) + C`. -/
noncomputable def retRound (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ}
    (hne : Ω'.Nonempty) (h0 : 0 < ω') (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω')
    (L S : Finset (ZMod N)) (x₀ y₀ : ZMod N) : Round Creg N where
  ι := ↥L × ↥S × ↥S
  fin := inferInstance
  b := fun _ => (L.card : ℝ)⁻¹ * ((S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹)
  b_nonneg := fun _ => by positivity
  child := fun ν => retPair P hne h0 h1 hreg L x₀ y₀ ν.1 (ν.2.1 + ν.2.2 - ν.1)
  σ := fun _ => 0
  σ_nonneg := fun _ => le_rfl

section round
variable (P : CellPair Creg N) {Ω' : Finset (ZMod N)} {ω' : ℝ} (hne : Ω'.Nonempty) (h0 : 0 < ω')
  (h1 : ω' ≤ 1) (hreg : IsRegularBohr Creg N Ω' ω') (L S : Finset (ZMod N)) (x₀ y₀ : ZMod N)


lemma retRound_I (a : ZMod N → ℝ) :
    ∑ ν, (retRound P hne h0 h1 hreg L S x₀ y₀).b ν *
        ((retRound P hne h0 h1 hreg L S x₀ y₀).child ν).I a =
      avg L (fun r => avg S fun s => avg S fun s' =>
        (retPair P hne h0 h1 hreg L x₀ y₀ r (s + s' - r)).I a) :=
  sum_trip L S (fun r s s' => (retPair P hne h0 h1 hreg L x₀ y₀ r (s + s' - r)).I a)

lemma retRound_Phi :
    ∑ ν, (retRound P hne h0 h1 hreg L S x₀ y₀).b ν *
        ((retRound P hne h0 h1 hreg L S x₀ y₀).child ν).Phi =
      avg L (fun r => avg S fun s => avg S fun s' =>
        (smoothW P.H₁ x₀ L (bohrSet N Ω' ω') r *
          smoothW P.H₂ y₀ L (bohrSet N Ω' ω') (s + s' - r)) ^ CellPair.theta) := by
  rw [← sum_trip L S (fun r s s' => (smoothW P.H₁ x₀ L (bohrSet N Ω' ω') r *
          smoothW P.H₂ y₀ L (bohrSet N Ω' ω') (s + s' - r)) ^ CellPair.theta)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change _ * (retPair P hne h0 h1 hreg L x₀ y₀ ν.1 (ν.2.1 + ν.2.2 - ν.1)).Phi = _
  unfold CellPair.Phi
  rw [retPair_u, retPair_v]
  rfl

lemma retRound_Lam (z : ZMod N) :
    ∑ ν, (retRound P hne h0 h1 hreg L S x₀ y₀).b ν *
        ((retRound P hne h0 h1 hreg L S x₀ y₀).child ν).Lam z =
      avg L (fun _ => avg S fun s => avg S fun s' =>
        conv (conv (pointMass (x₀ + y₀ + (s + s'))) (unifMeas (bohrPlus Creg Ω' ω')))
          (unifMeas (bohrPlus Creg Ω' ω')) z) := by
  rw [← sum_trip L S (fun _ s s' =>
        conv (conv (pointMass (x₀ + y₀ + (s + s'))) (unifMeas (bohrPlus Creg Ω' ω')))
          (unifMeas (bohrPlus Creg Ω' ω')) z)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change _ * (retPair P hne h0 h1 hreg L x₀ y₀ ν.1 (ν.2.1 + ν.2.2 - ν.1)).Lam z = _
  rw [retPair_Lam, show x₀ + (ν.1 : ZMod N) + (y₀ + ((ν.2.1 : ZMod N) + ν.2.2 - ν.1)) =
    x₀ + y₀ + ((ν.2.1 : ZMod N) + ν.2.2) by ring]
  rfl

end round

lemma avg_smooth_le {H : ZMod N → ℝ} (hH : ∀ x, 0 ≤ H x) (x₀ : ZMod N) {L C : Finset (ZMod N)}
    (hL : L.Nonempty) (hC : C.Nonempty) (e : ZMod N ≃ ZMod N) :
    avg L (fun r => smoothW H x₀ L C (e r)) ≤ locMean H x₀ L := by
  have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have h1 : ∑ r ∈ L, smoothW H x₀ L C (e r) ≤ ∑ r, smoothW H x₀ L C (e r) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ =>
      W58B.smoothW_nonneg hH x₀ L C _
  have h2 : ∑ r, smoothW H x₀ L C (e r) = L.card * locMean H x₀ L := by
    rw [← W58B.sum_smoothW H x₀ hC hL]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  unfold avg
  calc (L.card : ℝ)⁻¹ * ∑ r ∈ L, smoothW H x₀ L C (e r) ≤
        (L.card : ℝ)⁻¹ * (L.card * locMean H x₀ L) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) (inv_nonneg.mpr hLpos.le)
    _ = _ := by field_simp

/-- Dilates: positivity, regularity and nesting of the two widths. -/
lemma dil_widths (par : Par) (P : CellPair Creg N) {ωL ωS : ℝ} (hL : DilAt par P.Ω P.ω ωL)
    (hS : DilAt par P.Ω ωL ωS) :
    0 < ωL ∧ ωL ≤ 1 ∧ IsRegularBohr Creg N P.Ω ωL ∧ 0 < ωS ∧ ωS ≤ 1 ∧
      IsRegularBohr Creg N P.Ω ωS ∧ ωS ≤ ωL := by
  obtain ⟨hL0, hL1, hLreg⟩ := W55B.Measure.dilAt_bounds par P.nonempty hL P.ω_pos
  obtain ⟨hS0, hS1, hSreg⟩ := W55B.Measure.dilAt_bounds par P.nonempty hS hL0
  obtain ⟨hτ1, hτ0⟩ := W55B.Measure.tau_le P.nonempty
  have hω := P.ω_le
  have hLω : ωL ≤ P.ω := hL1.trans (by nlinarith [P.ω_pos])
  have hSL : ωS ≤ ωL := hS1.trans (by nlinarith)
  exact ⟨hL0, hLω.trans hω, hLreg, hS0, hSL.trans (hLω.trans hω), hSreg, hSL⟩

end W59A

open W59A W56A in
/-- Small potential bound for any return (`expect_rpow_quarter_le`):
`E (U W)^θ ≤ (u₀ v₀)^θ`. (Used for the small-mean pairs, class B.) -/
theorem return_potential_le (par : Par) (P : CellPair Creg N) {ωL ωS : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) (x₀ y₀ : ZMod N)
    (Ωc : Finset (ZMod N)) (ωc : ℝ) {A W : ℝ} (hC : PermittedAt par A W P.Ω ωS Ωc ωc) :
    avg (bohrSet N P.Ω ωL) (fun r => avg (bohrSet N P.Ω ωS) fun s =>
      avg (bohrSet N P.Ω ωS) fun s' =>
      (smoothW P.H₁ x₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) r *
        smoothW P.H₂ y₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) (s + s' - r)) ^ CellPair.theta) ≤
      (locMean P.H₁ x₀ (bohrSet N P.Ω ωL) * locMean P.H₂ y₀ (bohrSet N P.Ω ωL)) ^
        CellPair.theta := by
  classical
  obtain ⟨-, h0, -⟩ := hC
  obtain ⟨hL0, -, -, hS0, -, -, -⟩ := dil_widths par P hL hS
  have hLne := bohr_ne P.Ω hL0.le
  have hSne := bohr_ne P.Ω hS0.le
  have hCne := bohr_ne Ωc h0.le
  set L := bohrSet N P.Ω ωL with hLdef
  set S := bohrSet N P.Ω ωS with hSdef
  set C := bohrSet N Ωc ωc with hCdef
  set c : ℝ := (L.card : ℝ)⁻¹ * ((S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹) with hc
  have hH₁ : ∀ x, 0 ≤ P.H₁ x := fun x => (P.H₁_mem x).1
  have hH₂ : ∀ x, 0 ≤ P.H₂ x := fun x => (P.H₂_mem x).1
  have hTne : (L ×ˢ (S ×ˢ S)).Nonempty := hLne.product (hSne.product hSne)
  have hw1 : ∑ _i ∈ L ×ˢ (S ×ˢ S), c = 1 := by
    have hl : (L.card : ℝ) ≠ 0 := by exact_mod_cast hLne.card_pos.ne'
    have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast hSne.card_pos.ne'
    rw [Finset.sum_const, Finset.card_product, Finset.card_product, nsmul_eq_mul, hc]
    push_cast
    field_simp
  have hEU : ∑ i ∈ L ×ˢ (S ×ˢ S), c * smoothW P.H₁ x₀ L C i.1 ≤ locMean P.H₁ x₀ L := by
    rw [← sum_trip' L S (fun r _ _ => smoothW P.H₁ x₀ L C r)]
    simp only [avg_const' hSne]
    exact avg_smooth_le hH₁ x₀ hLne hCne (Equiv.refl _)
  have hEW : ∑ i ∈ L ×ˢ (S ×ˢ S), c * smoothW P.H₂ y₀ L C (i.2.1 + i.2.2 - i.1) ≤
      locMean P.H₂ y₀ L := by
    rw [← sum_trip' L S (fun r s s' => smoothW P.H₂ y₀ L C (s + s' - r)), avg_rot]
    refine W58B.avg_le_const hSne fun s _ => W58B.avg_le_const hSne fun s' _ => ?_
    exact avg_smooth_le hH₂ y₀ hLne hCne (Equiv.subLeft (s + s'))
  have key := expect_rpow_quarter_le (L ×ˢ (S ×ˢ S)) hTne (fun _ => c)
    (fun i => smoothW P.H₁ x₀ L C i.1) (fun i => smoothW P.H₂ y₀ L C (i.2.1 + i.2.2 - i.1))
    (fun i _ => by positivity)
    hw1 (fun i _ => W58B.smoothW_nonneg hH₁ x₀ L C _) (fun i _ => W58B.smoothW_nonneg hH₂ y₀ L C _)
    hEU hEW
  rw [← sum_trip' L S (fun r s s' => (smoothW P.H₁ x₀ L C r *
    smoothW P.H₂ y₀ L C (s + s' - r)) ^ ((1 : ℝ) / 4))] at *
  unfold CellPair.theta
  exact key
open W59A W56A in
/-- The returning round at a center: children indexed by `(r, s, s') ∈ L × S × S` with cells
`x₀ + r + C`, `y₀ + (s + s' - r) + C` and the localized weights restricted to them (paper
L1227-L1232).  Its three fragments are: the integral is preserved up to `O(e^b ζ)`
(`regular_translation_bound`), the potential equals `E (U W)^θ` and is bounded by `(u₀v₀)^θ` via
`expect_rpow_quarter_le`, and the child measures average to `δ_{x₀+y₀}*ν*m_{C⁺}*m_{C⁺}`. -/
theorem return_round (par : Par) (P : CellPair Creg N) {a : ZMod N → ℝ}
    (ha : ∀ z, |a z| ≤ 3 * Real.exp par.b) {ωL ωS : ℝ}
    (hL : DilAt par P.Ω P.ω ωL) (hS : DilAt par P.Ω ωL ωS) (x₀ y₀ : ZMod N)
    (Ωc : Finset (ZMod N)) (ωc : ℝ) {A W : ℝ} (hC : PermittedAt par A W P.Ω ωS Ωc ωc)
    (G₁ : ZMod N → ℝ) :
    ∃ rd : Round Creg N, (∀ z, rd.σ z = 0) ∧
      (∀ ν, (rd.child ν).Ω = Ωc ∧ (rd.child ν).ω = ωc) ∧
      rd.FragI a G₁ (locI P a (bohrSet N P.Ω ωL) (bohrSet N P.Ω ωS) x₀ y₀)
        (10 * Real.exp par.b * par.ζ) ∧
      rd.FragP (avg (bohrSet N P.Ω ωL) fun r => avg (bohrSet N P.Ω ωS) fun s =>
        avg (bohrSet N P.Ω ωS) fun s' =>
          (smoothW P.H₁ x₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) r *
            smoothW P.H₂ y₀ (bohrSet N P.Ω ωL) (bohrSet N Ωc ωc) (s + s' - r)) ^ CellPair.theta) ∧
      rd.FragL (conv (conv (centerNu (bohrSet N P.Ω ωS) x₀ y₀)
        (unifMeas (bohrPlus Creg Ωc ωc))) (unifMeas (bohrPlus Creg Ωc ωc))) := by
  classical
  have hC' := hC
  obtain ⟨hne, h0, h1, hreg, hsub, -, -, -⟩ := hC'
  obtain ⟨hL0, hL1, hLreg, hS0, hS1, hSreg, hSL⟩ := dil_widths par P hL hS
  have hLne := bohr_ne P.Ω hL0.le
  have hSne := bohr_ne P.Ω hS0.le
  have hCne := bohr_ne Ωc h0.le
  have hζ0 := par.hζ0
  have hζ1 := par.hζ1
  set L := bohrSet N P.Ω ωL with hLdef
  set S := bohrSet N P.Ω ωS with hSdef
  set C := bohrSet N Ωc ωc with hCdef
  set τ : ℝ := 1 / (Creg * P.Ω.card) with hτ
  have hτ0 : 0 ≤ τ := (W55B.Measure.tau_le P.nonempty).2.le
  set M : ℝ := 3 * Real.exp par.b with hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (ha 0)
  refine ⟨retRound P hne h0 h1 hreg L S x₀ y₀, fun z => rfl, fun ν => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · -- integral
    unfold Round.FragI
    simp only [retRound, mul_zero, Finset.sum_const_zero, add_zero]
    change locI P a L S x₀ y₀ ≤ ∑ ν, (retRound P hne h0 h1 hreg L S x₀ y₀).b ν *
      ((retRound P hne h0 h1 hreg L S x₀ y₀).child ν).I a + _
    rw [retRound_I]
    -- the integrals of the children
    have hI : ∀ r s s', (retPair P hne h0 h1 hreg L x₀ y₀ r (s + s' - r)).I a =
        avg C (fun t => avg C fun t' =>
          locW P.H₁ x₀ L (r + t) * locW P.H₂ y₀ L (s + s' - r + t') *
            a (x₀ + y₀ + (s + s' + (t + t')))) := by
      intro r s s'
      rw [retPair_I]
      refine avg_congr_on fun t _ => avg_congr_on fun t' _ => ?_
      rw [show x₀ + y₀ + (r + (s + s' - r) + (t + t')) = x₀ + y₀ + (s + s' + (t + t')) by ring]
    simp_rw [hI]
    rw [reorder5 L S C (fun r s s' t t' =>
      locW P.H₁ x₀ L (r + t) * locW P.H₂ y₀ L (s + s' - r + t') *
        a (x₀ + y₀ + (s + s' + (t + t'))))]
    have hlocI : locI P a L S x₀ y₀ =
        avg S (fun s => avg S fun s' => avg L fun r =>
          locW P.H₁ x₀ L r * locW P.H₂ y₀ L (s + s' - r) * a (x₀ + y₀ + (s + s'))) := by
      unfold locI
      exact avg_rot L S _
    have hbd := abs_avg2_sub_le (A := C) (B := C) hCne hCne
      (F := fun t t' => avg S fun s => avg S fun s' => avg L fun r =>
        locW P.H₁ x₀ L (r + t) * locW P.H₂ y₀ L (s + s' - r + t') *
          a (x₀ + y₀ + (s + s' + (t + t'))))
      (G := fun _ _ => locI P a L S x₀ y₀)
      (c := 4 * (par.ζ / 100) * M + 4 * (par.ζ / 50) * M) (by
        intro t ht t' ht'
        have hsubm : ∀ {u : ZMod N}, u ∈ C → u ∈ bohrSet N P.Ω (τ * (par.ζ / 100) * ωS) := by
          intro u hu
          have := hsub hu
          rwa [show τ * (par.ζ / 100) * ωS = 1 / (Creg * P.Ω.card) * par.ζ / 100 * ωS by
            rw [hτ]; ring]
        have htL : t ∈ bohrSet N P.Ω (τ * (par.ζ / 100) * ωL) :=
          BohrRegular.bohrSet_mono P.Ω
            (mul_le_mul_of_nonneg_left hSL (mul_nonneg hτ0 (by positivity))) (hsubm ht)
        have he : t + t' ∈ bohrSet N P.Ω (τ * (par.ζ / 50) * ωS) := by
          refine BohrRegular.bohrSet_mono P.Ω (le_of_eq ?_)
            (bohrSet_add_subset N P.Ω t (hsubm ht) t' (hsubm ht'))
          ring
        have := shift_pair par P.nonempty hL0 hL1 hLreg hS0 hS1 hSreg (M := M)
          (locW P.H₁ x₀ L) (locW P.H₂ y₀ L) (fun m => a (x₀ + y₀ + m))
          (fun x => ⟨W58B.locW_nonneg (fun x => (P.H₁_mem x).1) _ _ _,
            W58B.locW_le_one P.H₁_mem _ _ _⟩)
          (fun x => ⟨W58B.locW_nonneg (fun x => (P.H₂_mem x).1) _ _ _,
            W58B.locW_le_one P.H₂_mem _ _ _⟩)
          (fun m => ha _) (t := t) (t' := t') htL he
        rw [← hlocI] at this
        exact this)
    simp only [avg_const' hCne] at hbd
    have hfin := (abs_le.1 hbd).1
    have hε : 4 * (par.ζ / 100) * M + 4 * (par.ζ / 50) * M ≤ 10 * Real.exp par.b * par.ζ := by
      rw [hM]
      have : 0 ≤ Real.exp par.b * par.ζ := mul_nonneg (Real.exp_pos _).le hζ0.le
      nlinarith
    linarith
  · -- potential
    exact (retRound_Phi P hne h0 h1 hreg L S x₀ y₀).le
  · -- measure
    intro z
    change (0 : ℝ) + _ ≤ _
    rw [zero_add, retRound_Lam, avg_const' hLne]
    refine le_of_eq ?_
    unfold centerNu
    rw [conv_conv_avg2]

end BasecaseSetup
end MultilinearJumps

end
