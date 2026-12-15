module

public import MultipleRecurrence.Analysis.BasecaseSetup
public import MultipleRecurrence.Analysis.BasecaseSetupFacts
public import MultipleRecurrence.Analysis.BasecaseRounds
public import MultipleRecurrence.Analysis.BasecaseParameters

/-! # Summing the rounds over cell pairs, and (d1) from the round construction
Appendix A, proof of Lemma `basecase`: iterating the rounds gives a finite weighted family of
admissible cell pairs at every level; summing (stepI), (stepP), (stepL) over it feeds
`basecase_rounds_sum`, and (d1) follows from the parameter arithmetic. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps
namespace BasecaseSetup
namespace Iterate

variable {N : ℕ} [NeZero N] {C : ℝ}

/-- A finite weighted family of cell pairs. -/
structure Lvl (C : ℝ) (N : ℕ) [NeZero N] where
  ι : Type
  fin : Fintype ι
  w : ι → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  pair : ι → CellPair C N

instance (L : Lvl C N) : Fintype L.ι := L.fin

/-- The starting family: one pair with weight one. -/
def start (P₀ : CellPair C N) : Lvl C N where
  ι := Unit
  fin := inferInstance
  w := fun _ => 1
  w_nonneg := fun _ => zero_le_one
  pair := fun _ => P₀

/-- The children of a family. -/
def next (rd : ℕ → CellPair C N → Round C N) (r : ℕ) (L : Lvl C N) : Lvl C N where
  ι := Σ i : L.ι, (rd r (L.pair i)).ι
  fin := inferInstance
  w := fun x => L.w x.1 * (rd r (L.pair x.1)).b x.2
  w_nonneg := fun _ => mul_nonneg (L.w_nonneg _) ((rd r _).b_nonneg _)
  pair := fun x => (rd r (L.pair x.1)).child x.2

/-- The levels. -/
def levels (rd : ℕ → CellPair C N → Round C N) (P₀ : CellPair C N) : ℕ → Lvl C N
  | 0 => start P₀
  | r + 1 => next rd r (levels rd P₀ r)

/-- Weighted sum of a quantity over the pairs of a family. -/
def lsum (L : Lvl C N) (F : CellPair C N → ℝ) : ℝ := ∑ i, L.w i * F (L.pair i)

/-- Weighted sum of the stopping measures at a point. -/
def ssum (rd : ℕ → CellPair C N → Round C N) (r : ℕ) (L : Lvl C N) (z : ZMod N) : ℝ :=
  ∑ i, L.w i * (rd r (L.pair i)).σ z

lemma lsum_next (rd : ℕ → CellPair C N → Round C N) (r : ℕ) (L : Lvl C N)
    (F : CellPair C N → ℝ) :
    lsum (next rd r L) F =
      ∑ i, L.w i * ∑ ν, (rd r (L.pair i)).b ν * F ((rd r (L.pair i)).child ν) := by
  unfold lsum
  change ∑ x : (Σ i : L.ι, (rd r (L.pair i)).ι), L.w x.1 * (rd r (L.pair x.1)).b x.2 *
    F ((rd r (L.pair x.1)).child x.2) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => by ring

lemma lsum_mono (L : Lvl C N) {F G : CellPair C N → ℝ} (h : ∀ i, F (L.pair i) ≤ G (L.pair i)) :
    lsum L F ≤ lsum L G :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (L.w_nonneg i)

lemma adm_levels {Adm : ℕ → CellPair C N → Prop} {R : ℕ}
    {rd : ℕ → CellPair C N → Round C N} {P₀ : CellPair C N} (h0 : Adm 0 P₀)
    (hch : ∀ r < R, ∀ P, Adm r P → ∀ ν, Adm (r + 1) ((rd r P).child ν)) :
    ∀ r ≤ R, ∀ i, Adm r ((levels rd P₀ r).pair i) := by
  intro r
  induction r with
  | zero => intro _ i; exact h0
  | succ r ih =>
    intro hr x
    exact hch r (by omega) _ (ih (by omega) x.1) x.2

lemma Phi_nonneg (P : CellPair C N) : 0 ≤ P.Phi := by
  have hu0 : 0 ≤ P.u := Facts.avg_nonneg _ fun x => (P.H₁_mem x).1
  have hv0 : 0 ≤ P.v := Facts.avg_nonneg _ fun x => (P.H₂_mem x).1
  exact Real.rpow_nonneg (mul_nonneg hu0 hv0) _

lemma Phi_le_one (P : CellPair C N) : P.Phi ≤ 1 := by
  have hu0 : 0 ≤ P.u := Facts.avg_nonneg _ fun x => (P.H₁_mem x).1
  have hv0 : 0 ≤ P.v := Facts.avg_nonneg _ fun x => (P.H₂_mem x).1
  have hu1 : P.u ≤ 1 := Facts.avg_le_one (Facts.cell_nonempty _ P.ω_pos _) fun x => (P.H₁_mem x).2
  have hv1 : P.v ≤ 1 := Facts.avg_le_one (Facts.cell_nonempty _ P.ω_pos _) fun x => (P.H₂_mem x).2
  exact Real.rpow_le_one (mul_nonneg hu0 hv0) (by nlinarith) (by unfold CellPair.theta; norm_num)

end Iterate

variable {N : ℕ} [NeZero N] {C : ℝ}

theorem iterate_rounds_bound {Adm : ℕ → CellPair C N → Prop} {R : ℕ} {a G₁ : ZMod N → ℝ}
    {η γ c p : ℝ} (hη : 0 ≤ η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 1 ≤ c)
    (hG₁ : ∀ z, 0 ≤ G₁ z) (ha : ∀ z, a z ≤ Real.exp p)
    (hclaim : ∀ r < R, ∀ P : CellPair C N, Adm r P → ∃ rd : Round C N,
      rd.StepI P a G₁ η ∧ rd.StepP P γ ∧ rd.StepL P c ∧ ∀ ν, Adm (r + 1) (rd.child ν))
    (P₀ : CellPair C N) (hΩ : P₀.Ω = {0}) (hω : P₀.ω = 1) (h0 : Adm 0 P₀) :
    P₀.I a ≤ Real.exp p * (1 - γ) ^ R + η / γ +
      2 * ((R + 1) * c ^ R) * ((Fintype.card (ZMod N) : ℝ)⁻¹ * ∑ z, G₁ z) := by
  classical
  have : Nonempty (Round C N) :=
    ⟨{ ι := PEmpty, fin := inferInstance, b := PEmpty.elim, b_nonneg := fun v => v.elim,
       child := PEmpty.elim, σ := fun _ => 0, σ_nonneg := fun _ => le_rfl }⟩
  choose! rd hrd using hclaim
  open Iterate in
  have hadm := adm_levels (R := R) (rd := rd) (P₀ := P₀) h0
    (fun r hr P hP ν => (hrd r hr P hP).2.2.2 ν)
  open Iterate in
  exact (by
    set L := levels rd P₀ with hL
    have hnext : ∀ r, L (r + 1) = next rd r (L r) := fun r => rfl
    have hI : ∀ r < R, lsum (L r) (fun P => P.I a) ≤ lsum (L (r + 1)) (fun P => P.I a) +
        η * lsum (L r) CellPair.Phi + 2 * ∑ z, G₁ z * ssum rd r (L r) z := by
      intro r hr
      rw [hnext, lsum_next]
      have h1 : lsum (L r) (fun P => P.I a) ≤ ∑ i, (L r).w i *
          (∑ ν, (rd r ((L r).pair i)).b ν * ((rd r ((L r).pair i)).child ν).I a +
            η * ((L r).pair i).Phi + 2 * ∑ z, G₁ z * (rd r ((L r).pair i)).σ z) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (hrd r hr _ (hadm r hr.le i)).1 ((L r).w_nonneg i)
      refine h1.trans (le_of_eq ?_)
      have e3 : ∑ z, G₁ z * ssum rd r (L r) z =
          ∑ i, (L r).w i * ∑ z, G₁ z * (rd r ((L r).pair i)).σ z := by
        unfold ssum
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring
      rw [e3]
      unfold lsum
      have e4 : ∀ i, (L r).w i *
          (∑ ν, (rd r ((L r).pair i)).b ν * ((rd r ((L r).pair i)).child ν).I a +
            η * ((L r).pair i).Phi + 2 * ∑ z, G₁ z * (rd r ((L r).pair i)).σ z) =
          (L r).w i * ∑ ν, (rd r ((L r).pair i)).b ν * ((rd r ((L r).pair i)).child ν).I a +
            η * ((L r).w i * ((L r).pair i).Phi) +
            2 * ((L r).w i * ∑ z, G₁ z * (rd r ((L r).pair i)).σ z) := fun i => by ring
      simp only [e4, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hP : ∀ r < R, lsum (L (r + 1)) CellPair.Phi ≤ (1 - γ) * lsum (L r) CellPair.Phi := by
      intro r hr
      rw [hnext, lsum_next]
      calc _ ≤ ∑ i, (L r).w i * ((1 - γ) * ((L r).pair i).Phi) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (hrd r hr _ (hadm r hr.le i)).2.1 ((L r).w_nonneg i)
        _ = _ := by
            unfold lsum; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
    have hS : ∀ r < R, ∀ z, ssum rd r (L r) z + lsum (L (r + 1)) (fun P => P.Lam z) ≤
        c * lsum (L r) (fun P => P.Lam z) := by
      intro r hr z
      rw [hnext, lsum_next]
      unfold ssum
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ i, (L r).w i * (c * ((L r).pair i).Lam z) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← mul_add ((L r).w i)]
            exact mul_le_mul_of_nonneg_left
              ((hrd r hr _ (hadm r hr.le i)).2.2.1 z) ((L r).w_nonneg i)
        _ = _ := by
            unfold lsum; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
    have hfin : lsum (L R) (fun P => P.I a) ≤ Real.exp p * lsum (L R) CellPair.Phi := by
      unfold lsum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (CellPair.I_le_exp_Phi _ ha) ((L R).w_nonneg i)
    have h00 : ∀ F : CellPair C N → ℝ, lsum (L 0) F = F P₀ := by
      intro F
      have : L 0 = start P₀ := rfl
      rw [this]
      change ∑ _i : Unit, (1 : ℝ) * F P₀ = F P₀
      simp
    have key := basecase_rounds_sum (G := ZMod N) R (fun r => lsum (L r) (fun P => P.I a))
      (fun r => lsum (L r) CellPair.Phi) (fun r z => ssum rd r (L r) z)
      (fun r z => lsum (L r) (fun P => P.Lam z)) G₁ (p := p) hη hγ0 hγ1 hc
      (fun r => Finset.sum_nonneg fun i _ => mul_nonneg ((L r).w_nonneg i) (Phi_nonneg _))
      (by simp only [h00]; exact Phi_le_one _) hG₁
      (fun r z => Finset.sum_nonneg fun i _ =>
        mul_nonneg ((L r).w_nonneg i) ((rd r ((L r).pair i)).σ_nonneg z))
      (fun r z => Finset.sum_nonneg fun i _ =>
        mul_nonneg ((L r).w_nonneg i) (CellPair.Lam_nonneg _ z))
      hI hP hS hfin
    simp only [h00, Lam_whole P₀ hΩ hω] at key
    rw [← Finset.sum_mul, mul_comm (∑ z, G₁ z)] at key
    exact key)

theorem d1_of_round_claim {Adm : ℕ → CellPair C N → Prop} {f g : ZMod N → ℝ}
    {p β ε c₁ γ η κ b B₀ : ℝ} {R : ℕ}
    (hp : 2 ≤ p) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc₁0 : 0 < c₁) (hc₁1 : c₁ ≤ 1)
    (hf0 : ∀ z, 0 ≤ f z) (hf : ∀ z, f z ≤ Real.exp p) (hg0 : ∀ z, 0 ≤ g z)
    (hgmom : (Fintype.card (ZMod N) : ℝ)⁻¹ * ∑ z, g z ^ (1 + β) ≤ Real.exp ((1 + β) * p))
    (hγ : γ = c₁ * ε ^ 2) (hη : η = γ * Real.exp (-(10 * p)))
    (hκ : κ = (η * Real.exp (-p) / 100) ^ (1 / (1 - CellPair.theta : ℝ)))
    (hR : R = ⌈12 * p / γ⌉₊) (hB₀ : B₀ = (R + 1) * (32 / κ) ^ R)
    (hb : b = 2 * p + β⁻¹ * (Real.log (2 * B₀) + (1 + β) * p + 10 * p))
    (hclaim : ∀ r < R, ∀ P : CellPair C N, Adm r P → ∃ rd : Round C N,
      rd.StepI P (truncA f g ε b) (tailG g b) η ∧ rd.StepP P γ ∧ rd.StepL P (32 / κ) ∧
        ∀ ν, Adm (r + 1) (rd.child ν))
    (hAdm0 : ∀ P : CellPair C N, P.Ω = {0} → P.ω = 1 → Adm 0 P)
    (H₁ H₂ : ZMod N → ℝ) (h₁ : ∀ x, 0 ≤ H₁ x ∧ H₁ x ≤ 1) (h₂ : ∀ y, 0 ≤ H₂ y ∧ H₂ y ≤ 1)
    (hC : 1 ≤ C) :
    ((Fintype.card (ZMod N) : ℝ)⁻¹) ^ 2 *
      ∑ x, ∑ y, H₁ x * H₂ y * (f (x + y) - (1 + ε) * g (x + y)) ≤ Real.exp (-(4 * p)) := by
  have _ := hf0
  have _ := hβ1
  obtain ⟨P₀, hΩ, hω, hH₁, hH₂⟩ := exists_whole hC H₁ H₂ h₁ h₂
  have hγpos : 0 < γ := by rw [hγ]; positivity
  have hγ1 : γ ≤ 1 := by
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    calc γ = c₁ * ε ^ 2 := hγ
      _ ≤ 1 * 1 := mul_le_mul hc₁1 hε2 (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hηpos : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by
    have : Real.exp (-(10 * p)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hη]
    calc γ * Real.exp (-(10 * p)) ≤ 1 * 1 :=
          mul_le_mul hγ1 this (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hbase0 : 0 < η * Real.exp (-p) / 100 := by positivity
  have hbase1 : η * Real.exp (-p) / 100 ≤ 1 := by
    have : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : η * Real.exp (-p) ≤ 1 * 1 :=
      mul_le_mul hη1 this (Real.exp_pos _).le zero_le_one
    linarith
  have hκpos : 0 < κ := by rw [hκ]; exact Real.rpow_pos_of_pos hbase0 _
  have hκ1 : κ ≤ 1 := by
    rw [hκ]
    exact Real.rpow_le_one hbase0.le hbase1 (by unfold CellPair.theta; norm_num)
  have hc32 : 1 ≤ 32 / κ := by rw [le_div_iff₀ hκpos]; linarith
  have main := iterate_rounds_bound (Adm := Adm) (R := R) (a := truncA f g ε b)
    (G₁ := tailG g b) (η := η) (γ := γ) (c := 32 / κ) (p := p) hηpos.le hγpos hγ1 hc32
    (tailG_nonneg g b) (truncA_le hε0.le hg0 hf) hclaim P₀ hΩ hω (hAdm0 P₀ hΩ hω)
  have hE : (Fintype.card (ZMod N) : ℝ)⁻¹ * ∑ z, tailG g b z ≤
      Real.exp (-(β * b)) * Real.exp ((1 + β) * p) := by
    have h1 : ∑ z, tailG g b z ≤ ∑ z, Real.exp (-(β * b)) * g z ^ (1 + β) :=
      Finset.sum_le_sum fun z _ => tail_le_moment (b := b) hβ0 (hg0 z)
    rw [← Finset.mul_sum] at h1
    calc _ ≤ (Fintype.card (ZMod N) : ℝ)⁻¹ *
            (Real.exp (-(β * b)) * ∑ z, g z ^ (1 + β)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.exp (-(β * b)) * ((Fintype.card (ZMod N) : ℝ)⁻¹ * ∑ z, g z ^ (1 + β)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgmom (Real.exp_pos _).le
  have hexp : Real.exp (-(β * b)) * Real.exp ((1 + β) * p) =
      Real.exp ((1 + β) * p - β * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hB₀1 : 1 ≤ B₀ := by
    rw [hB₀]
    have h1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by have := (Nat.cast_nonneg R : (0 : ℝ) ≤ R); linarith
    have h2 : (1 : ℝ) ≤ (32 / κ) ^ R := one_le_pow₀ hc32
    nlinarith
  have hpar := basecase_parameters_bound (p := p) (β := β) (γ := γ) (B₀ := B₀)
    (by linarith) hβ0 hγpos hγ1 hB₀1 R (by rw [hR]; exact Nat.le_ceil _)
  rw [← hb, ← hη] at hpar
  have hLHS : ((Fintype.card (ZMod N) : ℝ)⁻¹) ^ 2 *
      ∑ x, ∑ y, H₁ x * H₂ y * (f (x + y) - (1 + ε) * g (x + y)) =
      P₀.I (fun z => f z - (1 + ε) * g z) := by
    rw [I_whole P₀ hΩ hω, hH₁, hH₂]
  rw [hLHS]
  calc _ ≤ P₀.I (truncA f g ε b) := I_truncation_increases P₀ f g ε b hε0.le
    _ ≤ _ := main
    _ ≤ Real.exp p * (1 - γ) ^ R + η / γ +
          2 * B₀ * (Real.exp (-(β * b)) * Real.exp ((1 + β) * p)) := by
        rw [← hB₀]
        have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * B₀)
        linarith
    _ ≤ Real.exp (-(4 * p)) := by
        rw [hexp]
        exact hpar

end BasecaseSetup
end MultilinearJumps

end
