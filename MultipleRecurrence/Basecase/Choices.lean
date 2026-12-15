module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MultipleRecurrence.Basecase.CapShape
public import MultipleRecurrence.Analysis.AllowedRefinements

/-! # Order of choices

`order_of_choices`: the rank increment `A`, the width loss `W`, the caps `Dmax`, `Wmax` and the
torus parameter `Pn` are chosen explicitly and bounded by powers of `par.V`. The bookkeeping uses
a uniform polynomial-boundedness predicate `PBp` on functions of `(par, R)`. -/

@[expose] public section

namespace MultilinearJumps
namespace BasecaseSetup
namespace W59B

/-- `f` is nonnegative and bounded by a fixed power of `par.V` on all parameter bundles with
`PolyBdd par R Cp`. -/
def PBp (Cp : ℕ) (f : Par → ℕ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ par R, PolyBdd par R Cp → 0 ≤ f par R ∧ f par R ≤ par.V ^ n

lemma V_ge (par : Par) : 6 ≤ par.V :=
  AllowedRefinements.Ok.six_le (p := par.p) (ε := par.ε) (β := par.β)
    ⟨par.hp, par.hβ0, par.hβ1, par.hε0, par.hε1⟩

lemma PBp.mono {Cp : ℕ} {f g : Par → ℕ → ℝ} (hf : PBp Cp f)
    (h0 : ∀ par R, PolyBdd par R Cp → 0 ≤ g par R)
    (h : ∀ par R, PolyBdd par R Cp → g par R ≤ f par R) : PBp Cp g := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, fun par R hp => ⟨h0 par R hp, (h par R hp).trans (hn par R hp).2⟩⟩

lemma PBp.const (Cp : ℕ) {c : ℝ} (hc : 0 ≤ c) : PBp Cp (fun _ _ => c) := by
  refine ⟨⌈c⌉₊, fun par R _ => ⟨hc, ?_⟩⟩
  calc c ≤ ⌈c⌉₊ := Nat.le_ceil c
    _ ≤ (2 : ℝ) ^ ⌈c⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈c⌉₊)).le
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [V_ge par]) _

lemma PBp.add {Cp : ℕ} {f g : Par → ℕ → ℝ} (hf : PBp Cp f) (hg : PBp Cp g) :
    PBp Cp (fun par R => f par R + g par R) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨n + m + 1, fun par R hp => ?_⟩
  obtain ⟨a0, a1⟩ := hn par R hp
  obtain ⟨b0, b1⟩ := hm par R hp
  have hV := V_ge par
  generalize par.V = V at *
  have a2 : V ^ n ≤ V ^ (n + m) := pow_le_pow_right₀ (by linarith) (by omega)
  have a3 : V ^ m ≤ V ^ (n + m) := pow_le_pow_right₀ (by linarith) (by omega)
  have a4 : 0 ≤ V ^ (n + m) := pow_nonneg (by linarith) _
  refine ⟨by linarith, ?_⟩
  calc f par R + g par R ≤ 2 * V ^ (n + m) := by linarith
    _ ≤ V * V ^ (n + m) := mul_le_mul_of_nonneg_right (by linarith) a4
    _ = V ^ (n + m + 1) := by ring

lemma PBp.mul {Cp : ℕ} {f g : Par → ℕ → ℝ} (hf : PBp Cp f) (hg : PBp Cp g) :
    PBp Cp (fun par R => f par R * g par R) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨n + m, fun par R hp => ?_⟩
  obtain ⟨a0, a1⟩ := hn par R hp
  obtain ⟨b0, b1⟩ := hm par R hp
  rw [pow_add]
  exact ⟨mul_nonneg a0 b0, mul_le_mul a1 b1 b0 (a0.trans a1)⟩

lemma PBp.pow {Cp : ℕ} {f : Par → ℕ → ℝ} (hf : PBp Cp f) (k : ℕ) :
    PBp Cp (fun par R => f par R ^ k) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n * k, fun par R hp => ?_⟩
  obtain ⟨a0, a1⟩ := hn par R hp
  rw [pow_mul]
  exact ⟨pow_nonneg a0 _, pow_le_pow_left₀ a0 a1 k⟩

lemma PBp.of_le {Cp : ℕ} {f : Par → ℕ → ℝ} (n : ℕ) (h0 : ∀ par R, PolyBdd par R Cp → 0 ≤ f par R)
    (h : ∀ par R, PolyBdd par R Cp → f par R ≤ par.V ^ n) : PBp Cp f :=
  ⟨n, fun par R hp => ⟨h0 par R hp, h par R hp⟩⟩

/-! ### Facts on a parameter bundle -/

lemma c₂_pos (par : Par) : 0 < par.c₂ := by
  rw [par.hc₂, par.hδ]; have := par.hε0; positivity

lemma M_eq (par : Par) : par.M = 400 * par.κ⁻¹ := by
  have := par.hκ0
  rw [par.hM, c0]; field_simp

lemma M_ge (par : Par) : 400 ≤ par.M := by
  rw [M_eq]
  have h1 : 1 ≤ par.κ⁻¹ := (one_le_inv₀ par.hκ0).2 par.hκ1
  linarith

lemma log_two_M_sq_le (par : Par) :
    0 ≤ Real.log (2 * par.M ^ 2) ∧
      Real.log (2 * par.M ^ 2) ≤ 320000 + 2 * Real.log (1 / par.κ) := by
  have hκ := par.hκ0
  have e : 2 * par.M ^ 2 = 320000 * (par.κ⁻¹) ^ 2 := by rw [M_eq]; ring
  have hκi : 0 < par.κ⁻¹ := inv_pos.2 hκ
  constructor
  · apply Real.log_nonneg
    have := M_ge par
    nlinarith
  · rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow, one_div]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 320000 by norm_num)
    push_cast
    linarith

lemma q_facts (par : Par) : 1 ≤ qmax par ∧
    qmax par ≤ 1 + (2 * par.R₀ * par.j : ℝ) * (320000 + 2 * Real.log (1 / par.κ)) := by
  have h := log_two_M_sq_le par
  have h0 : (0:ℝ) ≤ 2 * par.R₀ * par.j := by positivity
  unfold qmax
  constructor
  · nlinarith [mul_nonneg h0 h.1]
  · have := mul_le_mul_of_nonneg_left h.2 h0
    linarith

lemma logκ_nonneg (par : Par) : 0 ≤ Real.log (1 / par.κ) :=
  Real.log_nonneg ((one_le_div par.hκ0).2 par.hκ1)

lemma logη_nonneg (par : Par) : 0 ≤ Real.log (1 / par.η) :=
  Real.log_nonneg ((one_le_div par.hη0).2 par.hη1)

lemma logζ_nonneg (par : Par) : 0 ≤ Real.log (1 / par.ζ) :=
  Real.log_nonneg ((one_le_div par.hζ0).2 par.hζ1)

variable {Cp : ℕ}

lemma pb_p : PBp Cp (fun par _ => par.p) :=
  PBp.of_le Cp (fun par _ _ => by linarith [par.hp]) (fun _ _ h => h.1)

lemma pb_logκ : PBp Cp (fun par _ => Real.log (1 / par.κ)) :=
  PBp.of_le Cp (fun par _ _ => logκ_nonneg par) (fun _ _ h => h.2.2.2.1)

lemma pb_logη : PBp Cp (fun par _ => Real.log (1 / par.η)) :=
  PBp.of_le Cp (fun par _ _ => logη_nonneg par) (fun _ _ h => h.2.2.1)

lemma pb_logζ : PBp Cp (fun par _ => Real.log (1 / par.ζ)) :=
  PBp.of_le Cp (fun par _ _ => logζ_nonneg par) (fun _ _ h => h.2.2.2.2.1)

lemma pb_R₀j : PBp Cp (fun par _ => (2 * par.R₀ * par.j : ℝ)) :=
  PBp.of_le Cp (fun par _ _ => by positivity) (fun _ _ h => h.2.2.2.2.2.1)

lemma pb_R : PBp Cp (fun _ R => (R : ℝ)) :=
  PBp.of_le Cp (fun _ _ _ => by positivity) (fun _ _ h => h.2.2.2.2.2.2.1)

lemma pb_c₂inv : PBp Cp (fun par _ => par.c₂⁻¹) :=
  PBp.of_le Cp (fun par _ _ => (inv_pos.2 (c₂_pos par)).le) (fun _ _ h => h.2.2.2.2.2.2.2)

lemma pb_q : PBp Cp (fun par _ => qmax par) := by
  have h := (PBp.const Cp (c := 1) (by norm_num)).add
    (pb_R₀j.mul ((PBp.const Cp (c := 320000) (by norm_num)).add
      ((PBp.const Cp (c := 2) (by norm_num)).mul pb_logκ)))
  exact h.mono (fun par _ _ => by linarith [(q_facts par).1])
    (fun par _ _ => (q_facts par).2)

/-! ### The explicit choices -/

/-- The base `2 + q_max + 100/c₂` of the rank increment. -/
noncomputable def Sq (par : Par) : ℝ := 2 + qmax par + 100 / par.c₂

/-- The rank increment `A`. -/
noncomputable def Aval (par : Par) : ℝ := Sq par ^ ⌈capShape⌉₊

/-- The rank cap `Dmax`. -/
noncomputable def Dval (par : Par) (R : ℕ) : ℝ := 1 + R * Aval par

/-- The logarithmic term shared by `W` and `Wmax`. -/
noncomputable def Lgval (par : Par) (R : ℕ) : ℝ :=
  Real.log (2000 * Creg * Dval par R / par.ζ)

/-- The width loss `W`. -/
noncomputable def Wval (par : Par) (R : ℕ) : ℝ :=
  (2 + Dval par R + qmax par + 100 / par.c₂) ^ ⌈capShape⌉₊ + 3 * Lgval par R

/-- The width cap `Wmax`. -/
noncomputable def Wmval (par : Par) (R : ℕ) : ℝ := R * Wval par R + 3 * Lgval par R

/-- First lower bound for the torus parameter. -/
noncomputable def Xval (par : Par) (R : ℕ) : ℝ :=
  2 + Dval par R + Real.log (2 + 600000 * Dval par R * Real.exp par.p * par.η⁻¹ *
    Real.exp (Wmval par R))

/-- Second lower bound for the torus parameter. -/
noncomputable def Yval (par : Par) (R : ℕ) : ℝ :=
  Dval par R * (Real.log 10 + Wmval par R) + Real.log (200 / par.η)

lemma rpow_le_npow {x : ℝ} (hx : 1 ≤ x) : x ^ capShape ≤ x ^ ⌈capShape⌉₊ := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil _)

lemma Sq_ge (par : Par) : 2 ≤ Sq par := by
  have := (q_facts par).1
  have := (inv_pos.2 (c₂_pos par)).le
  unfold Sq
  have : 0 ≤ 100 / par.c₂ := by have := c₂_pos par; positivity
  linarith

lemma A_nonneg (par : Par) : 0 ≤ Aval par := pow_nonneg (by linarith [Sq_ge par]) _

lemma D_ge (par : Par) (R : ℕ) : 1 ≤ Dval par R := by
  unfold Dval
  have := A_nonneg par
  have : (0 : ℝ) ≤ R := by positivity
  nlinarith

lemma S2_ge (par : Par) (R : ℕ) : 1 ≤ 2 + Dval par R + qmax par + 100 / par.c₂ := by
  have := D_ge par R
  have := (q_facts par).1
  have : 0 ≤ 100 / par.c₂ := by have := c₂_pos par; positivity
  linarith

lemma Lg_facts (par : Par) (R : ℕ) : 0 ≤ Lgval par R ∧
    Lgval par R ≤ 2000 * Creg * Dval par R + Real.log (1 / par.ζ) := by
  have hD := D_ge par R
  have hζ := par.hζ0
  have hC : Creg = 400 := rfl
  have hx : 0 < 2000 * Creg * Dval par R := by rw [hC]; linarith
  have e : 2000 * Creg * Dval par R / par.ζ = (2000 * Creg * Dval par R) * (1 / par.ζ) := by
    rw [mul_one_div]
  constructor
  · apply Real.log_nonneg
    rw [one_le_div hζ]
    have := par.hζ1
    rw [hC]; linarith
  · unfold Lgval
    rw [e, Real.log_mul hx.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos hx
    linarith

lemma logX_le {d p e w : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e) (hp : 0 ≤ p) (hw : 0 ≤ w) :
    0 ≤ Real.log (2 + 600000 * d * Real.exp p * e * Real.exp w) ∧
    Real.log (2 + 600000 * d * Real.exp p * e * Real.exp w) ≤
      603 + 600000 + d + p + Real.log e + w := by
  have hdpos : 0 < d := by linarith
  have hepos : 0 < e := by linarith
  have a1 : 1 ≤ 600000 * d := by linarith
  have a2 := Real.one_le_exp hp
  have a3 := Real.one_le_exp hw
  have hz1 : 1 ≤ 600000 * d * Real.exp p * e * Real.exp w :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) he) a3
  have hzpos : 0 < 600000 * d * Real.exp p * e * Real.exp w := by linarith
  constructor
  · exact Real.log_nonneg (by linarith)
  · have h1 : Real.log (2 + 600000 * d * Real.exp p * e * Real.exp w) ≤
        Real.log (3 * (600000 * d * Real.exp p * e * Real.exp w)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hzpos.ne'] at h1
    have hlz : Real.log (600000 * d * Real.exp p * e * Real.exp w) =
        Real.log 600000 + Real.log d + p + Real.log e + w := by
      rw [Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_exp, Real.log_exp]
      all_goals positivity
    rw [hlz] at h1
    have b1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
    have b2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 600000 by norm_num)
    have b3 := Real.log_le_sub_one_of_pos hdpos
    linarith

lemma W_nonneg (par : Par) (R : ℕ) : 0 ≤ Wval par R := by
  unfold Wval
  have := (Lg_facts par R).1
  have h2 : 0 ≤ (2 + Dval par R + qmax par + 100 / par.c₂) ^ ⌈capShape⌉₊ :=
    pow_nonneg (by linarith [S2_ge par R]) _
  positivity

lemma Wm_nonneg (par : Par) (R : ℕ) : 0 ≤ Wmval par R := by
  unfold Wmval
  have := (Lg_facts par R).1
  have := W_nonneg par R
  have : (0 : ℝ) ≤ R := by positivity
  positivity

lemma X_facts (par : Par) (R : ℕ) : 0 ≤ Xval par R ∧ Xval par R ≤
    2 + Dval par R + (603 + 600000 + Dval par R + par.p + Real.log (1 / par.η) +
      Wmval par R) := by
  have hη := par.hη0
  have he : 1 ≤ par.η⁻¹ := (one_le_inv₀ hη).2 par.hη1
  have hD := D_ge par R
  have := logX_le (p := par.p) hD he (by linarith [par.hp]) (Wm_nonneg par R)
  unfold Xval
  rw [one_div]
  constructor <;> linarith [this.1, this.2]

lemma Y_facts (par : Par) (R : ℕ) : 0 ≤ Yval par R ∧ Yval par R ≤
    Dval par R * (10 + Wmval par R) + (200 + Real.log (1 / par.η)) := by
  have hη := par.hη0
  have hη1 := par.hη1
  have hD := D_ge par R
  have hW := Wm_nonneg par R
  have hl10 : Real.log 10 ≤ 10 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num); linarith
  have hl10' : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have e : 200 / par.η = 200 * (1 / par.η) := by rw [mul_one_div]
  have hi : 1 ≤ 1 / par.η := (one_le_div hη).2 hη1
  have hl : Real.log (200 / par.η) = Real.log 200 + Real.log (1 / par.η) := by
    rw [e, Real.log_mul (by norm_num) (by positivity)]
  have hl2 : Real.log 200 ≤ 200 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 200 by norm_num); linarith
  have hl3 : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
  have hl4 : 0 ≤ Real.log (1 / par.η) := Real.log_nonneg hi
  unfold Yval
  rw [hl]
  constructor
  · have : 0 ≤ Dval par R * (Real.log 10 + Wmval par R) := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_left (show Real.log 10 + Wmval par R ≤ 10 + Wmval par R by
      linarith) (by linarith : 0 ≤ Dval par R)
    linarith

/-! ### Polynomial boundedness of the choices -/

lemma pb_Sq : PBp Cp (fun par _ => Sq par) := by
  have h := (PBp.const Cp (c := 2) (by norm_num)).add
    (pb_q.add ((PBp.const Cp (c := 100) (by norm_num)).mul pb_c₂inv))
  refine h.mono (fun par _ _ => by linarith [Sq_ge par]) (fun par _ _ => ?_)
  unfold Sq
  rw [div_eq_mul_inv]; linarith

lemma pb_A : PBp Cp (fun par _ => Aval par) := (pb_Sq.pow _)

lemma pb_D : PBp Cp Dval := by
  have h := (PBp.const Cp (c := 1) (by norm_num)).add (pb_R.mul pb_A)
  exact h.mono (fun par R _ => by linarith [D_ge par R]) (fun par R _ => le_of_eq rfl)

lemma pb_S2 : PBp Cp (fun par R => 2 + Dval par R + qmax par + 100 / par.c₂) := by
  have h := (((PBp.const Cp (c := 2) (by norm_num)).add pb_D).add pb_q).add
    ((PBp.const Cp (c := 100) (by norm_num)).mul pb_c₂inv)
  refine h.mono (fun par R _ => by linarith [S2_ge par R]) (fun par R _ => ?_)
  rw [div_eq_mul_inv]

lemma pb_Lg : PBp Cp Lgval := by
  have h := ((PBp.const Cp (c := 2000 * Creg) (by unfold Creg; norm_num)).mul pb_D).add pb_logζ
  exact h.mono (fun par R _ => (Lg_facts par R).1) (fun par R _ => (Lg_facts par R).2)

lemma pb_W : PBp Cp Wval := by
  have h := (pb_S2.pow ⌈capShape⌉₊).add ((PBp.const Cp (c := 3) (by norm_num)).mul pb_Lg)
  exact h.mono (fun par R _ => W_nonneg par R) (fun par R _ => le_of_eq rfl)

lemma pb_Wm : PBp Cp Wmval := by
  have h := (pb_R.mul pb_W).add ((PBp.const Cp (c := 3) (by norm_num)).mul pb_Lg)
  exact h.mono (fun par R _ => Wm_nonneg par R) (fun par R _ => le_of_eq rfl)

lemma pb_X : PBp Cp Xval := by
  have h := ((PBp.const Cp (c := 2) (by norm_num)).add pb_D).add
    ((((((PBp.const Cp (c := 603 + 600000) (by norm_num)).add pb_D).add pb_p).add pb_logη).add
      pb_Wm))
  exact h.mono (fun par R _ => (X_facts par R).1) (fun par R _ => (X_facts par R).2)

lemma pb_Y : PBp Cp Yval := by
  have h := (pb_D.mul ((PBp.const Cp (c := 10) (by norm_num)).add pb_Wm)).add
    ((PBp.const Cp (c := 200) (by norm_num)).add pb_logη)
  exact h.mono (fun par R _ => (Y_facts par R).1) (fun par R _ => (Y_facts par R).2)

end W59B

/-- **Order of choices** (node `basecase#order-of-choices`): the rank increment `A`, the width loss
`W`, the caps `Dmax`, `Wmax` and the torus parameter `P` are all `≤ V^{Cc}`, and `P` satisfies the
two hypotheses of `torus_bound_of_comp`. -/
theorem order_of_choices (Cp : ℕ) : ∃ Cc : ℕ, ∀ (par : Par) (R : ℕ), PolyBdd par R Cp →
    ∃ A W Dmax Wmax Pn : ℝ, 0 ≤ A ∧ 0 ≤ W ∧
      (2 + qmax par + 100 / par.c₂) ^ capShape ≤ A ∧
      (2 + Dmax + qmax par + 100 / par.c₂) ^ capShape +
        3 * Real.log (2000 * Creg * Dmax / par.ζ) ≤ W ∧
      1 + R * A ≤ Dmax ∧ R * W + 3 * Real.log (2000 * Creg * Dmax / par.ζ) ≤ Wmax ∧
      1 ≤ Dmax ∧ 0 ≤ Wmax ∧
      2 + Dmax + Real.log (2 + 600000 * Dmax * Real.exp par.p * par.η⁻¹ * Real.exp Wmax) ≤ Pn ∧
      Dmax * (Real.log 10 + Wmax) + Real.log (200 / par.η) ≤ Pn ∧
      Pn ≤ par.V ^ Cc := by
  obtain ⟨Cc, hCc⟩ := (W59B.pb_X (Cp := Cp)).add W59B.pb_Y
  refine ⟨Cc, fun par R hp => ?_⟩
  have hX := W59B.X_facts par R
  have hY := W59B.Y_facts par R
  have hS := W59B.Sq_ge par
  refine ⟨W59B.Aval par, W59B.Wval par R, W59B.Dval par R, W59B.Wmval par R,
    W59B.Xval par R + W59B.Yval par R, W59B.A_nonneg par, W59B.W_nonneg par R,
    W59B.rpow_le_npow (by unfold W59B.Sq at hS; linarith) |>.trans (le_of_eq rfl), ?_,
    le_of_eq rfl, le_of_eq rfl, W59B.D_ge par R, W59B.Wm_nonneg par R, ?_, ?_, (hCc par R hp).2⟩
  · unfold W59B.Wval W59B.Lgval
    have := W59B.rpow_le_npow (x := 2 + W59B.Dval par R + qmax par + 100 / par.c₂)
      (W59B.S2_ge par R)
    linarith
  · exact le_add_of_nonneg_right hY.1
  · exact le_add_of_nonneg_left hX.1

end BasecaseSetup
end MultilinearJumps

end
