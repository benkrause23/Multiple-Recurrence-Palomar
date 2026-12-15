module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.VecNotation

/-! # Separated ranks and the descent arithmetic

Elementary arithmetic used in the proof of Theorem 8.1: selection of ranks separated by `G₀`,
the primary descent factor, the auxiliary support bound, and the number of descent levels. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MultilinearJumps

universe u

namespace DescentArithmetic

private lemma card_filter_far_ge (s : Finset ℕ) (G₀ m : ℕ) (hm : ∀ x ∈ s, x ≤ m) :
    s.card ≤ (s.filter (fun x => x + G₀ ≤ m)).card + G₀ := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (fun x => x + G₀ ≤ m)
  have h2 : (s.filter (fun x => ¬ x + G₀ ≤ m)).card ≤ G₀ := by
    calc (s.filter (fun x => ¬ x + G₀ ≤ m)).card ≤ (Finset.Icc (m + 1 - G₀) m).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
          rw [Finset.mem_Icc]
          have := hm x hx1
          omega
      _ ≤ G₀ := by rw [Nat.card_Icc]; omega
  omega

end DescentArithmetic

theorem exists_separated_ranks (s : Finset ℕ) (r G₀ : ℕ) (hG : 1 ≤ G₀) (hs : r * G₀ < s.card) :
    ∃ f : Fin (r + 1) → ℕ, (∀ j, f j ∈ s) ∧ ∀ j : Fin r, f j.succ + G₀ ≤ f j.castSucc := by
  induction r generalizing s with
  | zero =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by simpa using hs)
    exact ⟨fun _ => x, fun _ => hx, fun j => j.elim0⟩
  | succ r ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by nlinarith)
    set m := s.max' hne with hmdef
    have hmm : m ∈ s := Finset.max'_mem s hne
    have hle : ∀ x ∈ s, x ≤ m := fun x hx => Finset.le_max' s x hx
    have hcard := DescentArithmetic.card_filter_far_ge s G₀ m hle
    obtain ⟨f, hf, hsep⟩ := ih (s.filter (fun x => x + G₀ ≤ m)) (by nlinarith)
    refine ⟨Fin.cons m f, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hmm
      · simpa using (Finset.mem_filter.mp (hf i)).1
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using (Finset.mem_filter.mp (hf 0)).2
      · have := hsep i
        simpa [← Fin.succ_castSucc] using this

theorem primary_descent {r₀ k : ℕ} (hr : 1 ≤ r₀) (hk : 2 * r₀ ≤ k) :
    ((k - k / r₀ : ℕ) : ℝ) ≤ (1 - 1 / (2 * r₀ : ℝ)) * k := by
  have hq : k / r₀ ≤ k := Nat.div_le_self _ _
  have hlt : k < (k / r₀ + 1) * r₀ := by
    have := Nat.lt_div_mul_add (a := k) (b := r₀) hr
    nlinarith [Nat.div_mul_le_self k r₀]
  have hq1 : 1 ≤ k / r₀ := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hk2 : k ≤ 2 * r₀ * (k / r₀) := by nlinarith
  rw [Nat.cast_sub hq]
  have hr' : (0 : ℝ) < 2 * r₀ := by positivity
  have h : (k : ℝ) ≤ 2 * r₀ * ((k / r₀ : ℕ) : ℝ) := by exact_mod_cast hk2
  have h2 : (k : ℝ) / (2 * r₀) ≤ ((k / r₀ : ℕ) : ℝ) := by
    rw [div_le_iff₀ hr']; linarith
  have : (1 - 1 / (2 * r₀ : ℝ)) * k = k - k / (2 * r₀) := by ring
  rw [this]; linarith

theorem auxiliary_support_bound {r₀ w : ℕ} (hr : 1 ≤ r₀) (hw : w ≤ 3 * r₀) :
    w - w / r₀ + 2 ≤ 3 * r₀ := by
  by_cases h : w + 2 ≤ 3 * r₀
  · generalize w / r₀ = q
    omega
  · have h2 : 2 ≤ w / r₀ := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    generalize w / r₀ = q at h2 ⊢
    omega

namespace DescentArithmetic

private lemma pow_bound (r₀ : ℕ) (hr : 1 ≤ r₀) (L : ℕ) :
    (1 - 1 / (2 * r₀ : ℝ)) ^ L ≤ Real.exp (-(L : ℝ) / (2 * r₀)) := by
  have hr' : (0 : ℝ) < 2 * r₀ := by positivity
  have hc : 0 ≤ 1 - 1 / (2 * r₀ : ℝ) := by
    have : (1 : ℝ) ≤ 2 * r₀ := by
      have : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr
      linarith
    have : 1 / (2 * r₀ : ℝ) ≤ 1 := by rw [div_le_one hr']; exact this
    linarith
  have h := Real.add_one_le_exp (-(1 / (2 * r₀ : ℝ)))
  calc (1 - 1 / (2 * r₀ : ℝ)) ^ L ≤ (Real.exp (-(1 / (2 * r₀ : ℝ)))) ^ L :=
        pow_le_pow_left₀ hc (by linarith) L
    _ = Real.exp (-(L : ℝ) / (2 * r₀)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

end DescentArithmetic

theorem descent_levels_suffice {r₀ t : ℕ} (hr : 1 ≤ r₀) (k : ℕ → ℕ) (hk0 : k 0 ≤ t)
    (hstep : ∀ ℓ, 2 * r₀ ≤ k ℓ → (k (ℓ + 1) : ℝ) ≤ (1 - 1 / (2 * r₀ : ℝ)) * k ℓ) :
    ∃ ℓ ≤ 1 + ⌈2 * r₀ * Real.log (2 + t)⌉₊, k ℓ < 2 * r₀ := by
  by_contra hcon
  push Not at hcon
  set L := 1 + ⌈2 * r₀ * Real.log (2 + t)⌉₊ with hL
  set c : ℝ := 1 - 1 / (2 * r₀ : ℝ) with hcdef
  have hr' : (0 : ℝ) < 2 * r₀ := by positivity
  have hc : 0 ≤ c := by
    have : (1 : ℝ) ≤ 2 * r₀ := by
      have : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr
      linarith
    have : 1 / (2 * r₀ : ℝ) ≤ 1 := by rw [div_le_one hr']; exact this
    rw [hcdef]; linarith
  have key : ∀ ℓ ≤ L, (k ℓ : ℝ) ≤ t * c ^ ℓ := by
    intro ℓ
    induction ℓ with
    | zero => intro _; simpa using (by exact_mod_cast hk0 : (k 0 : ℝ) ≤ t)
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep n (hcon n (by omega))
      calc (k (n + 1) : ℝ) ≤ c * k n := h2
        _ ≤ c * (t * c ^ n) := by gcongr
        _ = t * c ^ (n + 1) := by ring
  have hkL := key L le_rfl
  have hLge : 2 * (r₀ : ℝ) * Real.log (2 + t) ≤ L := by
    have := Nat.le_ceil (2 * (r₀ : ℝ) * Real.log (2 + t))
    have h2 : ((⌈2 * (r₀ : ℝ) * Real.log (2 + t)⌉₊ : ℕ) : ℝ) ≤ L := by
      rw [hL]; push_cast; linarith
    linarith
  have hpow := DescentArithmetic.pow_bound r₀ hr L
  have hexp : Real.exp (-(L : ℝ) / (2 * r₀)) ≤ 1 / (2 + t : ℝ) := by
    have ht : (0 : ℝ) < 2 + t := by positivity
    have : -(L : ℝ) / (2 * r₀) ≤ -Real.log (2 + t) := by
      rw [div_le_iff₀ hr']; nlinarith
    calc Real.exp (-(L : ℝ) / (2 * r₀)) ≤ Real.exp (-Real.log (2 + t)) := Real.exp_le_exp.2 this
      _ = 1 / (2 + t) := by rw [Real.exp_neg, Real.exp_log ht]; simp
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hlt : (k L : ℝ) < 1 := by
    calc (k L : ℝ) ≤ t * c ^ L := hkL
      _ ≤ t * (1 / (2 + t)) := by gcongr; exact hpow.trans hexp
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have h2 := hcon L le_rfl
  have : (2 : ℝ) ≤ k L := by
    have : 2 ≤ k L := by omega
    exact_mod_cast this
  linarith

end MultilinearJumps

end
