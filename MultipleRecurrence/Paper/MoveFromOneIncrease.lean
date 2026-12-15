module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import MultipleRecurrence.Paper.Subdivision

/-! # Proposition 2.2 from Lemma 4.1 (iterating density increases)

Source lines 380-398 of `sources/Multilinear_Jumps_Standalone.tex`. Graph nodes
`move#choose-parameters` and `move#iterate-lemma`.

* `compose` composes fates (moved-then-moved is one move to the last host, kept-then-`X` is `X`,
  deleted absorbs everything); `compose_spec` records length, `applyFates`, allowedness and the
  cost bound by the triangle inequality.
* `pseq K T` is the tower `p_0 = 256 K^2 log T`, `p_{j+1} = exp (p_j / (8 K))`, with the gap
  condition `gap_step` for `ε_{j+1} = η / 2^{j+2}`.
* `iterate` applies Lemma 4.1 `n` times; `move_of_oneincrease` concludes. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

namespace MoveFromOne

variable {m : ℕ}

open Paper

/-- Lemma 4.1 as a hypothesis on the constant `C₁`. -/
def OneIncrease (b : Fin m → ℤ) (C₀ C₁ : ℝ) : Prop :=
  ∀ P : Finset ℤ, IsDyadicRoot P →
      ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ P, |v i y| ≤ 1) →
      ∀ L : List Entry, (∀ a ∈ L, a.IsValid b C₀ P) → SiteCondition P L →
      HostsOrdered L →
      ∀ p p' ε : ℝ, (∀ I ∈ occupiedHosts L, Real.exp (-p) ≤ density L I) →
      0 < ε → ε < 1 / 2 → 2 * p' ≤ p → 4 ≤ 2 * p' →
      Real.exp (-p') * (2 + p + ε⁻¹) ^ C₁ ≤ ε →
      ∃ fates : List Fate, fates.length = L.length ∧
        (∀ q ∈ L.zip fates, q.2.IsAllowed b C₀ P q.1) ∧
        totalCost b v L fates ≤ ε * P.card ∧
        HostsOrdered (applyFates b L fates) ∧
        ∀ I ∈ occupiedHosts (applyFates b L fates),
          Real.exp (-p') ≤ density (applyFates b L fates) I

theorem applyFates_nil (b : Fin m → ℤ) (f : List Fate) : applyFates b [] f = [] := by
  simp [applyFates]

theorem applyFates_deleted (b : Fin m → ℤ) (a : Entry) (L : List Entry) (f : List Fate) :
    applyFates b (a :: L) (Fate.deleted :: f) = applyFates b L f := by
  simp [applyFates, Fate.result]

theorem applyFates_kept (b : Fin m → ℤ) (a : Entry) (L : List Entry) (f : List Fate) :
    applyFates b (a :: L) (Fate.kept :: f) = a :: applyFates b L f := by
  simp [applyFates, Fate.result]

theorem applyFates_moved (b : Fin m → ℤ) (a : Entry) (L : List Entry) (f : List Fate)
    (J : Finset ℤ) :
    applyFates b (a :: L) (Fate.moved J :: f) =
      { a with host := J, len := maxLen b J a.center } :: applyFates b L f := by
  simp [applyFates, Fate.result]

theorem totalCost_nil (b : Fin m → ℤ) (v : Fin m → ℤ → ℝ) (f : List Fate) :
    totalCost b v [] f = 0 := by
  simp [totalCost]

theorem totalCost_cons (b : Fin m → ℤ) (v : Fin m → ℤ → ℝ) (a : Entry) (L : List Entry)
    (g : Fate) (f : List Fate) :
    totalCost b v (a :: L) (g :: f) = g.cost b v a + totalCost b v L f := by
  simp [totalCost]

theorem forall_zip_cons {α β : Type} (P : α × β → Prop) (a : α) (c : β) (L : List α)
    (f : List β) : (∀ q ∈ (a :: L).zip (c :: f), P q) ↔ P (a, c) ∧ ∀ q ∈ L.zip f, P q := by
  simp [List.zip_cons_cons]

theorem applyFates_keepAll (b : Fin m → ℤ) (L : List Entry) :
    applyFates b L (List.replicate L.length Fate.kept) = L := by
  induction L with
  | nil => simp [applyFates_nil]
  | cons a L ih => simp [List.replicate_succ, applyFates_kept, ih]

theorem totalCost_keepAll (b : Fin m → ℤ) (v : Fin m → ℤ → ℝ) (L : List Entry) :
    totalCost b v L (List.replicate L.length Fate.kept) = 0 := by
  induction L with
  | nil => simp [totalCost_nil]
  | cons a L ih => simp [List.replicate_succ, totalCost_cons, ih, Fate.cost]

theorem allowed_keepAll (b : Fin m → ℤ) (C₀ : ℝ) (P : Finset ℤ) (L : List Entry) :
    ∀ q ∈ L.zip (List.replicate L.length Fate.kept), q.2.IsAllowed b C₀ P q.1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, List.replicate_succ, forall_zip_cons]
    exact ⟨trivial, ih⟩

theorem valid_applyFates (b : Fin m → ℤ) (C₀ : ℝ) (P : Finset ℤ) :
    ∀ (L : List Entry) (f : List Fate), (∀ a ∈ L, a.IsValid b C₀ P) →
      (∀ q ∈ L.zip f, q.2.IsAllowed b C₀ P q.1) → ∀ a ∈ applyFates b L f, a.IsValid b C₀ P := by
  intro L
  induction L with
  | nil => intro f _ _ a ha; simp [applyFates_nil] at ha
  | cons a L ih =>
    intro f hv hf a' ha'
    cases f with
    | nil => simp [applyFates] at ha'
    | cons g f =>
      have hv' : ∀ x ∈ L, x.IsValid b C₀ P := fun x hx => hv x (List.mem_cons_of_mem _ hx)
      rw [forall_zip_cons] at hf
      have hva := hv a List.mem_cons_self
      cases g with
      | deleted =>
        rw [applyFates_deleted] at ha'
        exact ih f hv' hf.2 a' ha'
      | kept =>
        rw [applyFates_kept] at ha'
        rcases List.mem_cons.1 ha' with rfl | h
        · exact hva
        · exact ih f hv' hf.2 a' h
      | moved J =>
        rw [applyFates_moved] at ha'
        rcases List.mem_cons.1 ha' with rfl | h
        · obtain ⟨h1, h2, h3⟩ := hf.1
          obtain ⟨hc, hd, hadm, hw⟩ := hva
          exact ⟨hc, h1, h3, hw⟩
        · exact ih f hv' hf.2 a' h

theorem siteSum_applyFates (b : Fin m → ℤ) (x : ℤ) :
    ∀ (L : List Entry) (f : List Fate), (∀ a ∈ L, 0 < a.weight) →
      (((applyFates b L f).filter fun a ↦ decide (a.center = x)).map Entry.weight).sum ≤
      ((L.filter fun a ↦ decide (a.center = x)).map Entry.weight).sum := by
  intro L
  induction L with
  | nil => intro f _; simp [applyFates_nil]
  | cons a L ih =>
    intro f hw
    have hw' : ∀ y ∈ L, 0 < y.weight := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have ha := hw a List.mem_cons_self
    cases f with
    | nil =>
      have h0 : applyFates b (a :: L) [] = [] := by simp [applyFates]
      rw [h0]
      simpa using Subdivision.weight_sum_nonneg (a :: L) hw (fun a ↦ decide (a.center = x))
    | cons g f =>
      have := ih f hw'
      cases g with
      | deleted =>
        rw [applyFates_deleted]
        by_cases h : a.center = x <;> simp [h] <;> linarith
      | kept =>
        rw [applyFates_kept]
        by_cases h : a.center = x <;> simp [h] <;> linarith
      | moved J =>
        rw [applyFates_moved]
        by_cases h : a.center = x <;> simp [h] <;> linarith

theorem site_applyFates (b : Fin m → ℤ) (P : Finset ℤ) (L : List Entry) (f : List Fate)
    (hw : ∀ a ∈ L, 0 < a.weight) (hs : SiteCondition P L) : SiteCondition P (applyFates b L f) :=
  fun x hx => (siteSum_applyFates b x L f hw).trans (hs x hx)


/-- Composition of fates: first `f₁` on `L`, then `f₂` on the surviving entries. -/
def compose : List Entry → List Fate → List Fate → List Fate
  | _ :: L, .deleted :: f₁, f₂ => .deleted :: compose L f₁ f₂
  | _ :: L, .kept :: f₁, h :: f₂ => h :: compose L f₁ f₂
  | _ :: L, .moved _ :: f₁, .deleted :: f₂ => .deleted :: compose L f₁ f₂
  | _ :: L, .moved J :: f₁, .kept :: f₂ => .moved J :: compose L f₁ f₂
  | _ :: L, .moved _ :: f₁, .moved J' :: f₂ => .moved J' :: compose L f₁ f₂
  | _, _, _ => []

theorem compose_spec (b : Fin m → ℤ) (C₀ : ℝ) (P : Finset ℤ) (v : Fin m → ℤ → ℝ) :
    ∀ (L : List Entry) (f₁ f₂ : List Fate), (∀ a ∈ L, 0 ≤ a.weight) →
      f₁.length = L.length → f₂.length = (applyFates b L f₁).length →
      (compose L f₁ f₂).length = L.length ∧
      applyFates b L (compose L f₁ f₂) = applyFates b (applyFates b L f₁) f₂ ∧
      ((∀ q ∈ L.zip f₁, q.2.IsAllowed b C₀ P q.1) →
        (∀ q ∈ (applyFates b L f₁).zip f₂, q.2.IsAllowed b C₀ P q.1) →
        ∀ q ∈ L.zip (compose L f₁ f₂), q.2.IsAllowed b C₀ P q.1) ∧
      totalCost b v L (compose L f₁ f₂) ≤
        totalCost b v L f₁ + totalCost b v (applyFates b L f₁) f₂ := by
  intro L
  induction L with
  | nil =>
    intro f₁ f₂ _ h1 h2
    have e1 : f₁ = [] := List.length_eq_zero_iff.1 (by simpa using h1)
    subst e1
    simp [compose, applyFates_nil, totalCost_nil]
  | cons a L ih =>
    intro f₁ f₂ hw h1 h2
    have hw' : ∀ y ∈ L, 0 ≤ y.weight := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have ha := hw a List.mem_cons_self
    cases f₁ with
    | nil => simp at h1
    | cons g f₁ =>
      have h1' : f₁.length = L.length := by simpa using h1
      cases g with
      | deleted =>
        rw [applyFates_deleted] at h2
        obtain ⟨i1, i2, i3, i4⟩ := ih f₁ f₂ hw' h1' h2
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [compose, i1]
        · simp [compose, applyFates_deleted, i2]
        · intro hf₁ hf₂
          rw [applyFates_deleted] at hf₂
          rw [forall_zip_cons] at hf₁
          simp only [compose]
          rw [forall_zip_cons]
          exact ⟨trivial, i3 hf₁.2 hf₂⟩
        · simp only [compose, totalCost_cons, applyFates_deleted]
          have : Fate.cost b v a Fate.deleted = a.weight := rfl
          simp only [this]
          linarith
      | kept =>
        rw [applyFates_kept] at h2
        cases f₂ with
        | nil => simp at h2
        | cons h f₂ =>
          have h2' : f₂.length = (applyFates b L f₁).length := by simpa using h2
          obtain ⟨i1, i2, i3, i4⟩ := ih f₁ f₂ hw' h1' h2'
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [compose, i1]
          · simp only [compose, applyFates_kept]
            cases h with
            | deleted => simp [applyFates_deleted, i2]
            | kept => simp [applyFates_kept, i2]
            | moved J => simp [applyFates_moved, i2]
          · intro hf₁ hf₂
            rw [applyFates_kept, forall_zip_cons] at hf₂
            rw [forall_zip_cons] at hf₁
            simp only [compose]
            rw [forall_zip_cons]
            exact ⟨hf₂.1, i3 hf₁.2 hf₂.2⟩
          · simp only [compose, totalCost_cons, applyFates_kept]
            have : Fate.cost b v a Fate.kept = 0 := rfl
            simp only [this]
            linarith
      | moved J0 =>
        rw [applyFates_moved] at h2
        cases f₂ with
        | nil => simp at h2
        | cons h f₂ =>
          have h2' : f₂.length = (applyFates b L f₁).length := by simpa using h2
          obtain ⟨i1, i2, i3, i4⟩ := ih f₁ f₂ hw' h1' h2'
          cases h with
          | deleted =>
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp [compose, i1]
            · simp [compose, applyFates_deleted, applyFates_moved, i2]
            · intro hf₁ hf₂
              rw [applyFates_moved, forall_zip_cons] at hf₂
              rw [forall_zip_cons] at hf₁
              simp only [compose]
              rw [forall_zip_cons]
              exact ⟨trivial, i3 hf₁.2 hf₂.2⟩
            · simp only [compose, totalCost_cons, applyFates_moved]
              have e1 : Fate.cost b v a Fate.deleted = a.weight := rfl
              have e2 : Fate.cost b v { a with host := J0, len := maxLen b J0 a.center }
                  Fate.deleted = a.weight := rfl
              have e3 : 0 ≤ Fate.cost b v a (Fate.moved J0) := by
                simp only [Fate.cost]; positivity
              simp only [e1, e2]
              linarith
          | kept =>
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp [compose, i1]
            · simp [compose, applyFates_kept, applyFates_moved, i2]
            · intro hf₁ hf₂
              rw [applyFates_moved, forall_zip_cons] at hf₂
              rw [forall_zip_cons] at hf₁
              simp only [compose]
              rw [forall_zip_cons]
              exact ⟨hf₁.1, i3 hf₁.2 hf₂.2⟩
            · simp only [compose, totalCost_cons, applyFates_moved]
              have e2 : Fate.cost b v { a with host := J0, len := maxLen b J0 a.center }
                  Fate.kept = 0 := rfl
              simp only [e2]
              linarith
          | moved J =>
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp [compose, i1]
            · simp [compose, applyFates_moved, i2]
            · intro hf₁ hf₂
              rw [applyFates_moved, forall_zip_cons] at hf₂
              rw [forall_zip_cons] at hf₁
              simp only [compose]
              rw [forall_zip_cons]
              refine ⟨?_, i3 hf₁.2 hf₂.2⟩
              obtain ⟨g1, g2, g3⟩ := hf₁.1
              obtain ⟨k1, k2, k3⟩ := hf₂.1
              exact ⟨k1, g2.trans k2, k3⟩
            · simp only [compose, totalCost_cons, applyFates_moved]
              have e : Fate.cost b v a (Fate.moved J) ≤
                  Fate.cost b v a (Fate.moved J0) +
                    Fate.cost b v { a with host := J0, len := maxLen b J0 a.center }
                      (Fate.moved J) := by
                simp only [Fate.cost]
                rw [← mul_add]
                refine mul_le_mul_of_nonneg_left ?_ ha
                exact abs_sub_le _ _ _
              linarith

/-- The tower of density parameters `p_0 = 256 K² log T`, `p_{j+1} = exp (p_j / (8K))`. -/
noncomputable def pseq (K T : ℝ) : ℕ → ℝ
  | 0 => 256 * K ^ 2 * Real.log T
  | j + 1 => Real.exp (pseq K T j / (8 * K))

theorem one_le_log {T : ℝ} (hT : 4 ≤ T) : 1 ≤ Real.log T := by
  have h1 : Real.exp 1 < T := by
    have := Real.exp_one_lt_three
    linarith
  have := (Real.lt_log_iff_exp_lt (by linarith : 0 < T)).2 h1
  exact this.le

theorem two_mul_le_exp {K x : ℝ} (hK : 1 ≤ K) (hx : 256 * K ^ 2 ≤ x) :
    2 * x ≤ Real.exp (x / (8 * K)) := by
  have hK0 : 0 < K := by linarith
  have hx0 : 0 ≤ x := by nlinarith
  have hy : 0 ≤ x / (8 * K) := by positivity
  have h := Real.quadratic_le_exp_of_nonneg hy
  have e : (x / (8 * K)) ^ 2 / 2 = x * x / (128 * K ^ 2) := by
    field_simp; ring
  have h2 : 2 * x ≤ x * x / (128 * K ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [e] at h
  linarith

theorem pseq_zero_ge {K T : ℝ} (hT : 4 ≤ T) : 256 * K ^ 2 ≤ pseq K T 0 := by
  have := one_le_log hT
  simp only [pseq]
  nlinarith [sq_nonneg K]

theorem pseq_pow_le {K T : ℝ} (hK : 1 ≤ K) (hT : 4 ≤ T) :
    ∀ j : ℕ, (2 : ℝ) ^ j * pseq K T 0 ≤ pseq K T j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 := pseq_zero_ge (K := K) hT
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : 256 * K ^ 2 ≤ pseq K T j := by nlinarith [sq_nonneg K]
    have := two_mul_le_exp hK h2
    change _ ≤ Real.exp (pseq K T j / (8 * K))
    rw [pow_succ]
    nlinarith

theorem pseq_ge_base {K T : ℝ} (hK : 1 ≤ K) (hT : 4 ≤ T) (j : ℕ) : 256 * K ^ 2 ≤ pseq K T j := by
  have h0 := pseq_zero_ge (K := K) hT
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have := pseq_pow_le hK hT j
  nlinarith [sq_nonneg K]

theorem pseq_double {K T : ℝ} (hK : 1 ≤ K) (hT : 4 ≤ T) (j : ℕ) :
    2 * pseq K T j ≤ pseq K T (j + 1) :=
  two_mul_le_exp hK (pseq_ge_base hK hT j)

theorem eps_inv_le {K T η : ℝ} (hK : 1 ≤ K) (hT : 4 ≤ T) (hη : 0 < η) (hηT : η⁻¹ ≤ T) (j : ℕ) :
    (η / 2 ^ (j + 2))⁻¹ ≤ pseq K T (j + 1) := by
  have hK0 : 0 < K := by linarith
  have hl := one_le_log hT
  have hT0 : 0 < T := by linarith
  have e1 : (η / 2 ^ (j + 2))⁻¹ = 2 ^ (j + 2) * η⁻¹ := by
    rw [inv_div]; ring
  have h2 : (2 : ℝ) ^ (j + 2) ≤ Real.exp ((j + 2 : ℕ) : ℝ) := by
    have h := Real.exp_nat_mul 1 (j + 2)
    rw [mul_one] at h
    rw [h]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have h3 : (2 : ℝ) ^ (j + 2) * η⁻¹ ≤ Real.exp (((j + 2 : ℕ) : ℝ) + Real.log T) := by
    rw [Real.exp_add, Real.exp_log hT0]
    exact mul_le_mul h2 hηT (by positivity) (Real.exp_pos _).le
  have h4 : ((j + 2 : ℕ) : ℝ) + Real.log T ≤ pseq K T j / (8 * K) := by
    have hp := pseq_pow_le hK hT j
    have hj : (j : ℝ) + 1 ≤ 2 ^ j := by
      have := Nat.lt_two_pow_self (n := j)
      exact_mod_cast this
    have hp0 : pseq K T 0 = 256 * K ^ 2 * Real.log T := rfl
    rw [le_div_iff₀ (by positivity)]
    rw [hp0] at hp
    push_cast
    have hx : (1 : ℝ) ≤ 2 ^ j := by linarith
    have hX1 : (1 : ℝ) ≤ 2 ^ j * Real.log T := by nlinarith
    have hXL : Real.log T ≤ 2 ^ j * Real.log T := by nlinarith
    have hXj : (j : ℝ) + 1 ≤ 2 ^ j * Real.log T := by nlinarith
    have hKX : K * (2 ^ j * Real.log T) ≤ K ^ 2 * (2 ^ j * Real.log T) := by
      apply mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith
  calc (η / 2 ^ (j + 2))⁻¹ = 2 ^ (j + 2) * η⁻¹ := e1
    _ ≤ _ := h3
    _ ≤ _ := Real.exp_le_exp.2 h4

theorem gap_step {K T η C₁ : ℝ} (hK : 1 ≤ K) (hT : 4 ≤ T) (hη : 0 < η) (hηT : η⁻¹ ≤ T)
    (hC : C₁ ≤ K) (j : ℕ) :
    Real.exp (-pseq K T j) * (2 + pseq K T (j + 1) + (η / 2 ^ (j + 2))⁻¹) ^ C₁ ≤
      η / 2 ^ (j + 2) := by
  have hK0 : 0 < K := by linarith
  set q := pseq K T j with hq
  set r := pseq K T (j + 1) with hr
  set ε := η / 2 ^ (j + 2) with hε
  have hε0 : 0 < ε := by positivity
  have hεr : ε⁻¹ ≤ r := eps_inv_le hK hT hη hηT j
  have hq0 : 256 * K ^ 2 ≤ q := pseq_ge_base hK hT j
  have hrd : 2 * q ≤ r := pseq_double hK hT j
  have hrexp : r = Real.exp (q / (8 * K)) := rfl
  have hr2 : 2 ≤ r := by nlinarith [sq_nonneg K]
  have hB1 : 1 ≤ 2 + r + ε⁻¹ := by
    have : 0 < ε⁻¹ := inv_pos.2 hε0
    linarith
  have hB3 : 2 + r + ε⁻¹ ≤ 3 * r := by linarith
  have s1 : (2 + r + ε⁻¹) ^ C₁ ≤ (2 + r + ε⁻¹) ^ K :=
    Real.rpow_le_rpow_of_exponent_le hB1 hC
  have s2 : (2 + r + ε⁻¹) ^ K ≤ (3 * r) ^ K :=
    Real.rpow_le_rpow (by linarith) hB3 hK0.le
  have s3 : (3 * r) ^ K = 3 ^ K * r ^ K := Real.mul_rpow (by norm_num) (by linarith)
  have s4 : r ^ K = Real.exp (q / 8) := by
    rw [hrexp, ← Real.exp_mul]
    congr 1
    field_simp
  have s5 : (3 : ℝ) ^ K ≤ Real.exp (2 * K) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.2
    have : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    nlinarith
  have s6 : Real.exp (-(q / 8)) ≤ ε := by
    have h1 : r ≤ Real.exp (q / 8) := by
      rw [hrexp]
      apply Real.exp_le_exp.2
      have : q / (8 * K) ≤ q / 8 := by
        apply div_le_div_of_nonneg_left (by nlinarith [sq_nonneg K]) (by norm_num) (by nlinarith)
      exact this
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ hε0 (hεr.trans h1)
  have s7 : Real.exp (-q) * (Real.exp (2 * K) * Real.exp (q / 8)) ≤ Real.exp (-(q / 8)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg K]
  calc Real.exp (-q) * (2 + r + ε⁻¹) ^ C₁
      ≤ Real.exp (-q) * (3 ^ K * r ^ K) := by
        apply mul_le_mul_of_nonneg_left (s1.trans (s2.trans s3.le)) (Real.exp_pos _).le
    _ ≤ Real.exp (-q) * (Real.exp (2 * K) * Real.exp (q / 8)) := by
        rw [s4]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right s5 (Real.exp_pos _).le
    _ ≤ _ := s7.trans s6

theorem exp_pseq_zero {K T : ℝ} (hT : 4 ≤ T) :
    Real.exp (pseq K T 0) = T ^ (256 * K ^ 2) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  simp only [pseq]
  congr 1
  ring


theorem density_pos {b : Fin m → ℤ} {C₀ : ℝ} {P : Finset ℤ} {L : List Entry}
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) : ∀ I ∈ occupiedHosts L, 0 < density L I := by
  intro I hI
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hI)
  obtain ⟨hc, hd, hadm, hw⟩ := hL a ha
  have hcard : (0 : ℝ) < (a.host.card : ℝ) := by
    exact_mod_cast Subdivision.card_pos_of_isDyadicIn hd
  have hnn : ∀ x ∈ ((L.filter fun e ↦ decide (e.host = a.host)).map Entry.weight), 0 ≤ x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (hL e (List.mem_of_mem_filter he)).2.2.2.le
  have hle := List.single_le_sum hnn a.weight
    (List.mem_map_of_mem (List.mem_filter.2 ⟨ha, by simp⟩))
  unfold density
  exact mul_pos (inv_pos.2 hcard) (lt_of_lt_of_le hw hle)

theorem exists_density_lower {b : Fin m → ℤ} {C₀ : ℝ} {P : Finset ℤ} {L : List Entry}
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ I ∈ occupiedHosts L, δ ≤ density L I := by
  by_cases hne : (occupiedHosts L).Nonempty
  · obtain ⟨I₀, hI₀, hmin⟩ := Finset.exists_min_image (occupiedHosts L) (density L) hne
    exact ⟨density L I₀, density_pos hL I₀ hI₀, hmin⟩
  · refine ⟨1, one_pos, fun I hI => ?_⟩
    exact absurd ⟨I, hI⟩ hne

theorem iterate {b : Fin m → ℤ} {C₀ C₁ K T η : ℝ} (hone : OneIncrease b C₀ C₁)
    (hK : 1 ≤ K) (hT : 4 ≤ T) (hηT : η⁻¹ ≤ T) (hC : C₁ ≤ K) (hη : 0 < η) (hη2 : η < 1 / 2)
    (P : Finset ℤ) (hP : IsDyadicRoot P) (v : Fin m → ℤ → ℝ) (hv : ∀ i, ∀ y ∈ P, |v i y| ≤ 1) :
    ∀ n : ℕ, ∀ L : List Entry, (∀ a ∈ L, a.IsValid b C₀ P) → SiteCondition P L →
      HostsOrdered L → (∀ I ∈ occupiedHosts L, Real.exp (-pseq K T n) ≤ density L I) →
      ∃ fates : List Fate, fates.length = L.length ∧
        (∀ q ∈ L.zip fates, q.2.IsAllowed b C₀ P q.1) ∧
        totalCost b v L fates ≤ η * (1 / 2 - 1 / 2 ^ (n + 1)) * P.card ∧
        HostsOrdered (applyFates b L fates) ∧
        ∀ I ∈ occupiedHosts (applyFates b L fates),
          Real.exp (-pseq K T 0) ≤ density (applyFates b L fates) I := by
  intro n
  induction n with
  | zero =>
    intro L hL hs ho hd
    refine ⟨List.replicate L.length Fate.kept, by simp, allowed_keepAll b C₀ P L, ?_, ?_, ?_⟩
    · rw [totalCost_keepAll]; norm_num
    · rw [applyFates_keepAll]; exact ho
    · rw [applyFates_keepAll]; exact hd
  | succ n ih =>
    intro L hL hs ho hd
    have hK0 : 0 < K := by linarith
    have h2n : (1 : ℝ) ≤ 2 ^ (n + 2) := one_le_pow₀ (by norm_num)
    have hε0 : 0 < η / 2 ^ (n + 2) := by positivity
    have hε2 : η / 2 ^ (n + 2) < 1 / 2 := by
      have : η / 2 ^ (n + 2) ≤ η := div_le_self hη.le h2n
      linarith
    have hdb := pseq_double hK hT n
    have hbase := pseq_ge_base hK hT n
    obtain ⟨f₁, hl1, ha1, hc1, ho1, hd1⟩ := hone P hP v hv L hL hs ho (pseq K T (n + 1))
      (pseq K T n) (η / 2 ^ (n + 2)) hd hε0 hε2 hdb (by nlinarith [sq_nonneg K])
      (gap_step hK hT hη hηT hC n)
    have hv1 := valid_applyFates b C₀ P L f₁ hL ha1
    have hs1 := site_applyFates b P L f₁ (fun a ha => (hL a ha).2.2.2) hs
    obtain ⟨f₂, hl2, ha2, hc2, ho2, hd2⟩ := ih (applyFates b L f₁) hv1 hs1 ho1 hd1
    obtain ⟨i1, i2, i3, i4⟩ := compose_spec b C₀ P v L f₁ f₂ (fun a ha => (hL a ha).2.2.2.le)
      hl1 hl2
    refine ⟨compose L f₁ f₂, i1, i3 ha1 ha2, ?_, ?_, ?_⟩
    · have hcard : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      have e : η / 2 ^ (n + 2) * P.card + η * (1 / 2 - 1 / 2 ^ (n + 1)) * P.card =
          η * (1 / 2 - 1 / 2 ^ (n + 1 + 1)) * P.card := by ring
      linarith
    · rw [i2]; exact ho2
    · rw [i2]; exact hd2

end MoveFromOne

variable {m : ℕ}

open Paper

theorem move_of_oneincrease (hm : 2 ≤ m) (b : Fin m → ℤ) (hb : Function.Injective b)
    (hb0 : ∀ i, b i ≠ 0) (C₀ : ℝ) (hC₀ : 8 * (Paper.bStar b : ℝ) ≤ C₀)
    (hone : ∃ C₁ : ℝ, ∀ P : Finset ℤ, Paper.IsDyadicRoot P →
      ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ P, |v i y| ≤ 1) →
      ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b C₀ P) → Paper.SiteCondition P L →
      Paper.HostsOrdered L →
      ∀ p p' ε : ℝ, (∀ I ∈ Paper.occupiedHosts L, Real.exp (-p) ≤ density L I) →
      0 < ε → ε < 1 / 2 → 2 * p' ≤ p → 4 ≤ 2 * p' →
      Real.exp (-p') * (2 + p + ε⁻¹) ^ C₁ ≤ ε →
      ∃ fates : List Paper.Fate, fates.length = L.length ∧
        (∀ q ∈ L.zip fates, q.2.IsAllowed b C₀ P q.1) ∧
        Paper.totalCost b v L fates ≤ ε * P.card ∧
        Paper.HostsOrdered (Paper.applyFates b L fates) ∧
        ∀ I ∈ Paper.occupiedHosts (Paper.applyFates b L fates),
          Real.exp (-p') ≤ density (Paper.applyFates b L fates) I) :
    ∃ C : ℝ, ∀ P : Finset ℤ, Paper.IsDyadicRoot P →
      ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ P, |v i y| ≤ 1) →
      ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b C₀ P) → Paper.SiteCondition P L →
      Paper.HostsOrdered L →
      ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∃ fates : List Paper.Fate, fates.length = L.length ∧
        (∀ p ∈ L.zip fates, p.2.IsAllowed b C₀ P p.1) ∧
        Paper.totalCost b v L fates ≤ η * P.card ∧
        Paper.HostsOrdered (Paper.applyFates b L fates) ∧
        (∑ I ∈ Paper.occupiedHosts (Paper.applyFates b L fates), (I.card : ℝ)) ≤
          (2 + η⁻¹) ^ C * P.card := by
  have _ := And.intro hm (And.intro hb (And.intro hb0 hC₀))
  obtain ⟨C₁, h⟩ := hone
  have hone' : MoveFromOne.OneIncrease b C₀ C₁ := h
  refine ⟨256 * (max C₁ 1) ^ 2, ?_⟩
  intro P hP v hv L hL hs ho η hη hη2
  have hK : 1 ≤ max C₁ 1 := le_max_right _ _
  have hC : C₁ ≤ max C₁ 1 := le_max_left _ _
  have hinv : 2 < η⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hη]; linarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 2 + η⁻¹ := ⟨_, rfl⟩
  have hT : 4 ≤ T := by rw [hTdef]; linarith
  have hηT : η⁻¹ ≤ T := by rw [hTdef]; linarith
  rw [← hTdef]
  obtain ⟨δ, hδ, hδle⟩ := MoveFromOne.exists_density_lower hL
  obtain ⟨n, hn⟩ := exists_nat_ge (-Real.log δ)
  have hpn : (n : ℝ) ≤ MoveFromOne.pseq (max C₁ 1) T n := by
    have h1 := MoveFromOne.pseq_pow_le hK hT n
    have h0 := MoveFromOne.pseq_ge_base hK hT 0
    have h2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have h3 : (256 : ℝ) ≤ MoveFromOne.pseq (max C₁ 1) T 0 := by
      nlinarith [sq_nonneg (max C₁ 1)]
    have h4 : (2 : ℝ) ^ n * 256 ≤ 2 ^ n * MoveFromOne.pseq (max C₁ 1) T 0 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have hdens : ∀ I ∈ occupiedHosts L,
      Real.exp (-MoveFromOne.pseq (max C₁ 1) T n) ≤ density L I := by
    intro I hI
    refine le_trans ?_ (hδle I hI)
    calc Real.exp (-MoveFromOne.pseq (max C₁ 1) T n) ≤ Real.exp (Real.log δ) := by
          apply Real.exp_le_exp.2; linarith
      _ = δ := Real.exp_log hδ
  obtain ⟨fates, hlen, hal, hcost, hord, hfin⟩ :=
    MoveFromOne.iterate hone' hK hT hηT hC hη hη2 P hP v hv n L hL hs ho hdens
  refine ⟨fates, hlen, hal, ?_, hord, ?_⟩
  · have hcard : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
    have : η * (1 / 2 - 1 / 2 ^ (n + 1)) ≤ η * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    nlinarith
  · -- the sum of sizes
    set L' := applyFates b L fates with hL'
    have hv' := MoveFromOne.valid_applyFates b C₀ P L fates hL hal
    have hs' := MoveFromOne.site_applyFates b P L fates (fun a ha => (hL a ha).2.2.2) hs
    have hw' : ∀ a ∈ L', 0 < a.weight := fun a ha => (hv' a ha).2.2.2
    have hgrid : ∀ I ∈ occupiedHosts L', I ∈ dyadicGrid P := by
      intro I hI
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hI)
      obtain ⟨hc, hd, hadm, hw⟩ := hv' a ha
      exact Subdivision.mem_dyadicGrid.2 ⟨Subdivision.subset_of_isDyadicIn hd, hd⟩
    have hpm := pathmass_left b C₀ P hP L' hv' hs' P (Subdivision.root_mem_dyadicGrid hP)
    have hsub : occupiedHosts L' ⊆ (dyadicGrid P).filter (· ⊆ P) := by
      intro I hI
      exact Finset.mem_filter.2 ⟨hgrid I hI,
        (Subdivision.mem_dyadicGrid.1 (hgrid I hI)).1⟩
    have hsum : ∑ I ∈ occupiedHosts L', density L' I * I.card ≤ P.card := by
      refine le_trans ?_ hpm
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun I hI _ => ?_
      exact Subdivision.density_mul_card_nonneg (Finset.mem_filter.1 hI).1 L' hw'
    have hE := MoveFromOne.exp_pseq_zero (K := max C₁ 1) hT
    calc ∑ I ∈ occupiedHosts L', (I.card : ℝ)
        ≤ ∑ I ∈ occupiedHosts L',
            Real.exp (MoveFromOne.pseq (max C₁ 1) T 0) * (density L' I * I.card) := by
          refine Finset.sum_le_sum fun I hI => ?_
          have h1 := hfin I hI
          have h2 : 1 ≤ Real.exp (MoveFromOne.pseq (max C₁ 1) T 0) * density L' I := by
            calc (1 : ℝ) = Real.exp (MoveFromOne.pseq (max C₁ 1) T 0) *
                  Real.exp (-MoveFromOne.pseq (max C₁ 1) T 0) := by
                  rw [← Real.exp_add]; simp
              _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          have h3 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
          nlinarith
      _ = Real.exp (MoveFromOne.pseq (max C₁ 1) T 0) *
            ∑ I ∈ occupiedHosts L', density L' I * I.card := by rw [Finset.mul_sum]
      _ ≤ Real.exp (MoveFromOne.pseq (max C₁ 1) T 0) * P.card :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = _ := by rw [hE]

end MultilinearJumps

end
