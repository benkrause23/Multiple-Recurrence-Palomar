module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Basic.Real.Basic

/-! # The dimension count behind "one quotient for many ranks"

If `r + 1` subspaces `L_k` all lie in `S ⊔ W` with `dim S = r`, then some `L_k` lies in
`(⨆_{j<k} L_j) ⊔ W`. -/

@[expose] public section


universe u

namespace MultilinearJumps

private theorem aux {V : Type u} [AddCommGroup V] [Module ℝ V]
    (S W : Submodule ℝ V) [FiniteDimensional ℝ S] (r : ℕ) (hr : Module.finrank ℝ S = r)
    (Lsub : Fin (r + 1) → Submodule ℝ V) (hL : ∀ k, Lsub k ≤ S ⊔ W) :
    ∃ k, Lsub k ≤ (⨆ j : Fin (r + 1), ⨆ (_ : j < k), Lsub j) ⊔ W := by
  by_contra hcon
  push Not at hcon
  let T : ℕ → Submodule ℝ V := fun n =>
    ⨆ j : Fin (r + 1), ⨆ (_ : j.val < n), Lsub j
  let M : ℕ → Submodule ℝ (V ⧸ W) := fun n => (T n).map W.mkQ
  have hTS : ∀ n, T n ≤ S ⊔ W := fun n =>
    iSup_le fun j => iSup_le fun _ => hL j
  have hMS : ∀ n, M n ≤ S.map W.mkQ := by
    intro n
    refine Submodule.map_le_iff_le_comap.2 ?_
    intro x hx
    have := hTS n hx
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 this
    refine Submodule.mem_comap.2 ⟨s, hs, ?_⟩
    simp [(Submodule.Quotient.mk_eq_zero W).2 hw]
  have : FiniteDimensional ℝ (S.map W.mkQ) := inferInstance
  have : ∀ n, FiniteDimensional ℝ (M n) := fun n =>
    Submodule.finiteDimensional_of_le (hMS n)
  have hmono : ∀ n, T n ≤ T (n + 1) := fun n =>
    iSup_mono fun j => iSup_mono' fun h => ⟨lt_trans h (Nat.lt_succ_self n), le_rfl⟩
  have hstep : ∀ n (hn : n < r + 1), M n < M (n + 1) := by
    intro n hn
    have hT : T (n + 1) = T n ⊔ Lsub ⟨n, hn⟩ := by
      apply le_antisymm
      · refine iSup_le fun j => iSup_le fun hj => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact le_sup_of_le_left (le_iSup₂_of_le j h le_rfl)
        · have : j = ⟨n, hn⟩ := Fin.ext h
          subst this; exact le_sup_right
      · exact sup_le (hmono n) (le_iSup₂_of_le ⟨n, hn⟩ (Nat.lt_succ_self n) le_rfl)
    refine lt_of_le_of_ne (Submodule.map_mono (hmono n)) ?_
    intro heq
    have hk := hcon ⟨n, hn⟩
    apply hk
    have h1 : Lsub ⟨n, hn⟩ ≤ T (n + 1) := by rw [hT]; exact le_sup_right
    intro x hx
    have hxm : W.mkQ x ∈ M n := by
      rw [heq]; exact Submodule.mem_map_of_mem (h1 hx)
    obtain ⟨y, hy, hyx⟩ := hxm
    have : x - y ∈ W := by
      have h2 : W.mkQ y = W.mkQ x := hyx
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      have h3 : (Submodule.Quotient.mk x : V ⧸ W) = Submodule.Quotient.mk y := h2.symm
      rw [h3, sub_self]
    have hyT : y ∈ (⨆ j : Fin (r + 1), ⨆ (_ : j < (⟨n, hn⟩ : Fin (r + 1))), Lsub j) := by
      have : (⨆ j : Fin (r + 1), ⨆ (_ : j < (⟨n, hn⟩ : Fin (r + 1))), Lsub j) = T n := rfl
      rw [this]; exact hy
    have : x = y + (x - y) := by abel
    rw [this]
    exact Submodule.add_mem_sup hyT ‹x - y ∈ W›
  have hcount : ∀ n, n ≤ r + 1 → n ≤ Module.finrank ℝ (M n) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := Submodule.finrank_lt_finrank_of_lt (hstep n (by omega))
      omega
  have h3 := hcount (r + 1) le_rfl
  have h4 : Module.finrank ℝ (M (r + 1)) ≤ r :=
    (Submodule.finrank_mono (hMS (r + 1))).trans (hr ▸ Submodule.finrank_map_le _ _)
  omega


/-- The dimension count behind "one quotient for many ranks" (proof of Theorem 8.1). -/
theorem exists_le_sup_prev_of_finrank {V : Type u} [AddCommGroup V] [Module ℝ V]
    (S W : Submodule ℝ V) [FiniteDimensional ℝ S]
    (Lsub : Fin (Module.finrank ℝ S + 1) → Submodule ℝ V)
    (hL : ∀ k, Lsub k ≤ S ⊔ W) :
    ∃ k, Lsub k ≤ (⨆ j : Fin (Module.finrank ℝ S + 1), ⨆ (_ : j < k), Lsub j) ⊔ W :=
  aux S W _ rfl Lsub hL

end MultilinearJumps

end
