module

public import MultipleRecurrence.Paper.OneIncChainProc

/-! # Lemma 4.1, Step 2: properties of the visiting procedure

Updates along a path, monotonicity of stopping, additivity of counts along the ancestors, and
the formula and the bound for the model of a list of updates. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncChain

/-- What one visit of `J` from the model `g` provides (`visit_exists`). -/
def VisOK (b : Fin m → ℤ) (C₀ pstar : ℝ) (P : Finset ℤ) (a lam : Fin m → ℝ)
    (v : Fin m → ℤ → ℝ) (J : Finset ℤ) (g : Fin m → ℤ → ℝ) (ups : List (Update m)) : Prop :=
  (∀ up ∈ ups, up.J = J) ∧ ChainValid b C₀ pstar P a lam v g ups ∧
    TestHolds b C₀ pstar a v (ups.foldl (applyUpdate b lam) g) J ∧
    ∀ i, ((cnt ups i : ℕ) : ℝ) * (a i ^ 2 / C₀ ^ 2 * J.card) ≤
      ∑ y ∈ J, (v i y - g i y) ^ 2 -
        ∑ y ∈ J, (v i y - (ups.foldl (applyUpdate b lam) g) i y) ^ 2

/-- What one visit provides. -/
def Cfg.VisitProp (c : Cfg m) (J : Finset ℤ) (g : Fin m → ℤ → ℝ) : Prop :=
  VisOK c.b c.C₀ c.pstar c.P c.a c.lam c.v J g (c.vis J g)

/-- The hypotheses on the data of the procedure. -/
structure Cfg.Spec (c : Cfg m) : Prop where
  root : Paper.IsDyadicRoot c.P
  hb0 : ∀ i, c.b i ≠ 0
  hC : 0 < c.C₀
  ha : ∀ i, 0 < c.a i
  hlam : ∀ i, c.lam i = c.a i / c.C₀ ^ 2
  vis : ∀ J ∈ dyadicGrid c.P, ∀ g, c.VisitProp J g

theorem model_append (b : Fin m → ℤ) (lam : Fin m → ℝ) (U W : List (Update m)) :
    model b lam (U ++ W) = W.foldl (applyUpdate b lam) (model b lam U) := by
  unfold model
  rw [List.foldl_append]

theorem model_nil (b : Fin m → ℤ) (lam : Fin m → ℝ) : model b lam [] = 0 := rfl

/-- The visit of `J` when the parent is not stopped. -/
theorem Cfg.V_visit {c : Cfg m} (hs : c.Spec) {J : Finset ℤ} (hJ : J ∈ dyadicGrid c.P)
    (hns : ¬ c.stpin J) :
    c.V J = c.vis J (model c.b c.lam (c.Uin J)) ∧
      c.VisitProp J (model c.b c.lam (c.Uin J)) ∧
      model c.b c.lam (c.U J) =
        (c.vis J (model c.b c.lam (c.Uin J))).foldl (applyUpdate c.b c.lam)
          (model c.b c.lam (c.Uin J)) := by
  classical
  have hV : c.V J = c.vis J (model c.b c.lam (c.Uin J)) := by
    rw [c.V_eq, ite_eq_right_of_eq_false _ _ (eq_false hns)]
  refine ⟨hV, hs.vis J hJ _, ?_⟩
  rw [c.U_eq, model_append, hV]

theorem Cfg.V_stopped {c : Cfg m} (J : Finset ℤ) (hs : c.stpin J) : c.V J = [] := by
  classical
  rw [c.V_eq, ite_eq_left_of_eq_true _ _ (eq_true hs)]

theorem Cfg.V_mem {c : Cfg m} (hs : c.Spec) {J : Finset ℤ} (hJ : J ∈ dyadicGrid c.P)
    {up : Update m} (hup : up ∈ c.V J) : up.J = J ∧ up.Valid c.b c.C₀ c.pstar c.P := by
  by_cases hst : c.stpin J
  · rw [Cfg.V_stopped J hst] at hup
    simp at hup
  · obtain ⟨hV, ⟨h1, h2, -⟩, -⟩ := c.V_visit hs hJ hst
    rw [hV] at hup
    exact ⟨h1 up hup, OneIncChain.chainValid_valid h2 up hup⟩

theorem Cfg.U_mem {c : Cfg m} (hs : c.Spec) {J : Finset ℤ} (hJ : J ∈ dyadicGrid c.P)
    {up : Update m} (hup : up ∈ c.U J) : ∃ D ∈ dyadicGrid c.P, J ⊆ D ∧ up ∈ c.V D := by
  revert up
  refine tree_ind hs.root (fun J => ∀ {up : Update m}, up ∈ c.U J →
    ∃ D ∈ dyadicGrid c.P, J ⊆ D ∧ up ∈ c.V D) ?_ ?_ J hJ
  · intro up hup
    rw [c.U_eq, c.Uin_root, List.nil_append] at hup
    exact ⟨c.P, Subdivision.root_mem_dyadicGrid hs.root, subset_rfl, hup⟩
  · intro J K hc ih up hup
    rw [c.U_eq, c.Uin_cov hs.root hc, List.mem_append] at hup
    rcases hup with hup | hup
    · obtain ⟨D, hD, hKD, hmem⟩ := ih hup
      exact ⟨D, hD, hc.2.2.1.subset.trans hKD, hmem⟩
    · exact ⟨J, hc.1, subset_rfl, hup⟩

/-- A count that is additive along appending adds up along the ancestors. -/
theorem Cfg.U_add {c : Cfg m} (hs : c.Spec) (f : List (Update m) → ℕ)
    (hf : ∀ l₁ l₂, f (l₁ ++ l₂) = f l₁ + f l₂) {J : Finset ℤ} (hJ : J ∈ dyadicGrid c.P) :
    f (c.U J) = ∑ D ∈ anc c.P J, f (c.V D) := by
  have hf0 : f [] = 0 := by
    have := hf [] []
    simpa using this
  refine tree_ind hs.root (fun J => f (c.U J) = ∑ D ∈ anc c.P J, f (c.V D)) ?_ ?_ J hJ
  · rw [c.U_eq, c.Uin_root, List.nil_append, anc_root hs.root, Finset.sum_singleton]
  · intro J K hc ih
    rw [c.U_eq, c.Uin_cov hs.root hc, hf, ih, anc_cov hs.root hc,
      Finset.sum_insert hc.not_mem_anc, add_comm]

/-- Stopping is inherited by descendants. -/
theorem Cfg.stp_mono {c : Cfg m} (hs : c.Spec) {J A : Finset ℤ} (hJ : J ∈ dyadicGrid c.P)
    (hA : A ∈ dyadicGrid c.P) (hJA : J ⊆ A) (h : c.stp A) : c.stp J := by
  refine tree_ind hs.root (fun J => ∀ A ∈ dyadicGrid c.P, J ⊆ A → c.stp A → c.stp J) ?_ ?_
    J hJ A hA hJA h
  · intro A hA hPA h
    have : A = c.P := Finset.Subset.antisymm (grid_subset hA) hPA
    rwa [← this]
  · intro J K hc ih A hA hJA h
    rcases hc.anc_eq hs.root hA hJA with rfl | hKA
    · exact h
    · rw [c.stp_iff]
      exact Or.inl ((c.stpin_cov hs.root hc).2 (ih A hA hKA h))

theorem Cfg.stp_exists {c : Cfg m} (hs : c.Spec) {J : Finset ℤ} (hJ : J ∈ dyadicGrid c.P)
    (h : c.stp J) : ∃ D ∈ dyadicGrid c.P, J ⊆ D ∧ ∃ i, c.T i < cnt (c.U D) i := by
  revert h
  refine tree_ind hs.root (fun J => c.stp J →
    ∃ D ∈ dyadicGrid c.P, J ⊆ D ∧ ∃ i, c.T i < cnt (c.U D) i) ?_ ?_ J hJ
  · intro h
    rcases (c.stp_iff c.P).1 h with h | h
    · exact absurd h c.stpin_root
    · exact ⟨c.P, Subdivision.root_mem_dyadicGrid hs.root, subset_rfl, h⟩
  · intro J K hc ih h
    rcases (c.stp_iff J).1 h with h | h
    · obtain ⟨D, hD, hKD, hi⟩ := ih ((c.stpin_cov hs.root hc).1 h)
      exact ⟨D, hD, hc.2.2.1.subset.trans hKD, hi⟩
    · exact ⟨J, hc.1, subset_rfl, h⟩

/-- If no node strictly between `J` and `A` is visited, the paths agree. -/
theorem Cfg.U_eq_of_empty {c : Cfg m} (hs : c.Spec) {J A : Finset ℤ} (hJ : J ∈ dyadicGrid c.P)
    (hA : A ∈ dyadicGrid c.P) (hJA : J ⊆ A)
    (hV : ∀ D ∈ dyadicGrid c.P, J ⊆ D → D ⊂ A → c.V D = []) : c.U J = c.U A := by
  refine tree_ind hs.root (fun J => ∀ A ∈ dyadicGrid c.P, J ⊆ A →
    (∀ D ∈ dyadicGrid c.P, J ⊆ D → D ⊂ A → c.V D = []) → c.U J = c.U A) ?_ ?_ J hJ A hA hJA hV
  · intro A hA hPA _
    have : A = c.P := Finset.Subset.antisymm (grid_subset hA) hPA
    rw [this]
  · intro J K hc ih A hA hJA hV
    rcases hc.anc_eq hs.root hA hJA with rfl | hKA
    · rfl
    · have hJA' : J ⊂ A := Finset.ssubset_of_ssubset_of_subset hc.2.2.1 hKA
      have h1 : c.V J = [] := hV J hc.1 subset_rfl hJA'
      rw [c.U_eq, c.Uin_cov hs.root hc, h1, List.append_nil]
      exact ih A hA hKA fun D hD hKD hDA => hV D hD (hc.2.2.1.subset.trans hKD) hDA

/-! ### The model of a list of updates -/

theorem foldl_apply_bound {c : Cfg m} (hs : c.Spec) {U : List (Update m)}
    (hU : ∀ up ∈ U, up.Valid c.b c.C₀ c.pstar c.P) (i : Fin m) (y : ℤ) :
    ∀ g₀ : Fin m → ℤ → ℝ, |(U.foldl (applyUpdate c.b c.lam) g₀) i y| ≤
      |g₀ i y| + (cnt U i : ℝ) * (c.lam i * c.C₀) := by
  have hlam : 0 ≤ c.lam i := by rw [hs.hlam]; have := hs.ha i; have := hs.hC; positivity
  induction U with
  | nil => intro g₀; simp [cnt]
  | cons up U ih =>
    intro g₀
    have hv := hU up (List.mem_cons_self ..)
    have h1 := ih (fun u hu => hU u (List.mem_cons_of_mem _ hu)) (applyUpdate c.b c.lam g₀ up)
    have h2 : |(applyUpdate c.b c.lam g₀ up) i y| ≤ |g₀ i y| +
        (if up.slot = i then c.lam i * c.C₀ else 0) := by
      unfold applyUpdate
      split_ifs with h1 h2 h2
      · refine (abs_add_le _ _).trans ?_
        have := abs_D_le hs.hb0 hv y
        rw [abs_mul, abs_of_nonneg hlam]
        gcongr
      · exact absurd h1.1.symm h2
      · rw [add_zero]
        linarith [mul_nonneg hlam hs.hC.le]
      · simp
    have h3 : (cnt (up :: U) i : ℝ) = cnt U i + (if up.slot = i then 1 else 0) := by
      unfold cnt
      by_cases hi : up.slot = i
      · simp [hi]
      · simp [hi]
    rw [List.foldl_cons, h3]
    split_ifs at h2 h3 ⊢ <;> nlinarith [mul_nonneg hlam hs.hC.le]

theorem Cfg.abs_model_le {c : Cfg m} (hs : c.Spec) {J : Finset ℤ} (hJ : J ∈ dyadicGrid c.P)
    (i : Fin m) (y : ℤ) :
    |model c.b c.lam (c.U J) i y| ≤ (cnt (c.U J) i : ℝ) * (c.lam i * c.C₀) := by
  have hU : ∀ up ∈ c.U J, up.Valid c.b c.C₀ c.pstar c.P := by
    intro up hup
    obtain ⟨D, hD, -, hmem⟩ := c.U_mem hs hJ hup
    exact (c.V_mem hs hD hmem).2
  have := foldl_apply_bound hs hU i y 0
  simpa [model] using this

theorem foldl_apply_eq {c : Cfg m} (y : ℤ) (i : Fin m) :
    ∀ (U : List (Update m)) (g₀ : Fin m → ℤ → ℝ), (∀ up ∈ U, y ∈ up.J) →
      (U.foldl (applyUpdate c.b c.lam) g₀) i y =
        g₀ i y + ((U.filter fun up => decide (up.slot = i)).map
          fun up => c.lam i * up.D c.b y).sum := by
  intro U
  induction U with
  | nil => intro g₀ _; simp
  | cons up U ih =>
    intro g₀ hU
    rw [List.foldl_cons, ih _ (fun u hu => hU u (List.mem_cons_of_mem _ hu))]
    have hy := hU up (List.mem_cons_self ..)
    by_cases hi : up.slot = i
    · simp [applyUpdate, hi, hy]
      ring
    · simp [applyUpdate, hi, Ne.symm hi]

theorem Cfg.model_eq {c : Cfg m} (hs : c.Spec) {J : Finset ℤ} (hJ : J ∈ dyadicGrid c.P)
    (i : Fin m) {y : ℤ} (hy : y ∈ J) :
    model c.b c.lam (c.U J) i y =
      (((c.U J).filter fun up => decide (up.slot = i)).map
        fun up => c.lam i * up.D c.b y).sum := by
  have h := foldl_apply_eq (c := c) y i (c.U J) 0 (fun up hup => by
    obtain ⟨D, hD, hJD, hmem⟩ := c.U_mem hs hJ hup
    rw [(c.V_mem hs hD hmem).1]
    exact hJD hy)
  simpa [model] using h

end OneIncChain

end MultilinearJumps

end
