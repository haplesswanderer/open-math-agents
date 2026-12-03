import OMAStatements.S_arxiv_2402_15311

open BigOperators Finset Set Filter

/-!
# Discrete comparison principle (Lemma 3.2 of arXiv:2402.15311)

`OMA.S_arxiv_2402_15311.main` is a deterministic maximum principle for weighted
graph systems: if `v` is a strict subsolution (`dv - Σ a (vⱼ - vᵢ) < du - Σ a (uⱼ - uᵢ)`
at every vertex and time, with `a ≥ 0`) and `v ≤ u` at time `0`, then `v ≤ u` for all
time.  The proof is the classic finite-set maximum argument: assuming `v - u` is
positive somewhere, the pair (time, vertex) where the difference `fun s => v s j - u s j`
attains its maximum over the compact interval `[0, t] × V` sits at a strictly positive
time `s₂` with a strictly negative derivative there (the subsolution inequality plus
`a ≥ 0` and maximality make the neighbour sum nonpositive); but maximality on the
left of `s₂` forces the within-derivative to be nonnegative (difference quotients
`≤ 0 / < 0`), contradiction.
-/

private theorem oma_graph_comparison
    (V : Type*) [Finite V] (N : V → Finset V) (a : ℝ → V → V → ℝ)
    (u v du dv : ℝ → V → ℝ)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ i : V, ∀ j ∈ N i, 0 ≤ a t i j)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ i : V, HasDerivWithinAt (fun s : ℝ => u s i) (du t i) (Set.Ici 0) t)
    (hv : ∀ t : ℝ, 0 ≤ t → ∀ i : V, HasDerivWithinAt (fun s : ℝ => v s i) (dv t i) (Set.Ici 0) t)
    (hineq : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      dv t i - ∑ j ∈ N i, a t i j * (v t j - v t i) <
        du t i - ∑ j ∈ N i, a t i j * (u t j - u t i))
    (h0 : ∀ i : V, v 0 i ≤ u 0 i) :
    ∀ t : ℝ, 0 ≤ t → ∀ i : V, v t i ≤ u t i := by
  intro t ht i
  by_contra hbad
  haveI : Fintype V := Fintype.ofFinite V
  letI : DecidableEq V := Classical.decEq V
  haveI : Nonempty V := ⟨i⟩
  -- Each difference function is continuous on `[0, t]`.
  have hcj : ∀ j : V, ContinuousOn (fun s : ℝ => v s j - u s j) (Icc 0 t) := fun j x hx =>
    ((hv x hx.1 j).sub (hu x hx.1 j)).continuousWithinAt.mono Icc_subset_Ici_self
  -- Each attains a maximum on the compact interval `[0, t]`.
  have hexj : ∀ j : V, ∃ s ∈ Icc (0 : ℝ) t, IsMaxOn (fun y : ℝ => v y j - u y j) (Icc 0 t) s :=
    fun j => IsCompact.exists_isMaxOn isCompact_Icc ⟨0, mem_Icc.mpr ⟨le_refl 0, ht⟩⟩ (hcj j)
  let s₀ : V → ℝ := fun j => Classical.choose (hexj j)
  have hprop : ∀ j : V, IsMaxOn (fun y : ℝ => v y j - u y j) (Icc 0 t) (s₀ j) :=
    fun j => (Classical.choose_spec (hexj j)).2
  -- Pick a vertex `j₂` whose maximum value is largest.
  obtain ⟨j₂, _, hjmax⟩ :
      ∃ j₂ ∈ (univ : Finset V), ∀ j' ∈ (univ : Finset V),
        v (s₀ j') j' - u (s₀ j') j' ≤ v (s₀ j₂) j₂ - u (s₀ j₂) j₂ :=
    Finset.exists_max_image (univ : Finset V) (fun j => v (s₀ j) j - u (s₀ j) j)
      Finset.univ_nonempty
  set s₂ := s₀ j₂ with hs₂name
  have hs₂mem : s₂ ∈ Icc (0 : ℝ) t := (Classical.choose_spec (hexj j₂)).1
  -- Global bound: every difference at every (time, vertex) of `[0, t] × V` is at most
  -- the value at `(s₂, j₂)`.
  have hglobal : ∀ s ∈ Icc (0 : ℝ) t, ∀ j : V,
      v s j - u s j ≤ v s₂ j₂ - u s₂ j₂ := fun s hs j =>
    calc v s j - u s j ≤ v (s₀ j) j - u (s₀ j) j := hprop j hs
      _ ≤ v (s₀ j₂) j₂ - u (s₀ j₂) j₂ := hjmax j (mem_univ j)
  have hpos : 0 < v s₂ j₂ - u s₂ j₂ := by
    have := hglobal t (mem_Icc.mpr ⟨ht, le_refl t⟩) i
    linarith [hbad]
  have hs₂pos : 0 < s₂ := by
    by_contra hnonpos
    have hse0 : s₂ = 0 := le_antisymm (le_of_not_gt hnonpos) hs₂mem.1
    rw [hse0] at hpos
    have := h0 j₂
    linarith
  -- Derivative of the maximal difference at `s₂`.
  have hderiv : HasDerivWithinAt (fun s : ℝ => v s j₂ - u s j₂) (dv s₂ j₂ - du s₂ j₂)
      (Set.Ici 0) s₂ :=
    (hv s₂ hs₂pos.le j₂).sub (hu s₂ hs₂pos.le j₂)
  -- The subsolution inequality forces the derivative to be strictly negative:
  -- the neighbour sum is nonpositive at the maximum.
  have hDsum : dv s₂ j₂ - du s₂ j₂ <
      ∑ j ∈ N j₂, a s₂ j₂ j * (v s₂ j - u s₂ j - (v s₂ j₂ - u s₂ j₂)) := by
    have H := hineq s₂ hs₂pos.le j₂
    have hrew : (∑ j ∈ N j₂, a s₂ j₂ j * (v s₂ j - v s₂ j₂)) -
        ∑ j ∈ N j₂, a s₂ j₂ j * (u s₂ j - u s₂ j₂) =
        ∑ j ∈ N j₂, a s₂ j₂ j * (v s₂ j - u s₂ j - (v s₂ j₂ - u s₂ j₂)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    linarith only [H, hrew]
  have hsumle : ∑ j ∈ N j₂, a s₂ j₂ j * (v s₂ j - u s₂ j - (v s₂ j₂ - u s₂ j₂)) ≤ 0 :=
    sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (ha s₂ hs₂pos.le j₂ j hj)
      (by linarith [hglobal s₂ hs₂mem j])
  have hDneg : dv s₂ j₂ - du s₂ j₂ < 0 := lt_of_lt_of_le hDsum hsumle
  -- But maximality on the left of `s₂` forces the within-derivative to be nonnegative.
  have hIco : Iio s₂ ∩ Ici (0 : ℝ) = Ico 0 s₂ := by
    ext z
    rw [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, Set.mem_Ico]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hclosure : s₂ ∈ closure (Iio s₂ ∩ Ici (0 : ℝ)) := by
    rw [hIco, closure_Ico (ne_of_lt hs₂pos)]
    exact mem_Icc.mpr ⟨hs₂pos.le, le_refl s₂⟩
  haveI : NeBot (nhdsWithin s₂ (Iio s₂ ∩ Ici (0 : ℝ))) :=
    (mem_closure_iff_nhdsWithin_neBot (x := s₂) (s := Iio s₂ ∩ Ici (0 : ℝ))).mp hclosure
  have hratio : Tendsto (fun y => ‖y - s₂‖⁻¹ *
      ‖v y j₂ - u y j₂ - (v s₂ j₂ - u s₂ j₂) - (y - s₂) • (dv s₂ j₂ - du s₂ j₂)‖)
      (nhdsWithin s₂ (Iio s₂ ∩ Ici (0 : ℝ))) (nhds 0) :=
    (hasDerivWithinAt_iff_tendsto.mp hderiv).mono_left
      (nhdsWithin_mono s₂ inter_subset_right)
  have hlb : ∀ᶠ y in nhdsWithin s₂ (Iio s₂ ∩ Ici (0 : ℝ)),
      ‖dv s₂ j₂ - du s₂ j₂‖ ≤ ‖y - s₂‖⁻¹ *
        ‖v y j₂ - u y j₂ - (v s₂ j₂ - u s₂ j₂) - (y - s₂) • (dv s₂ j₂ - du s₂ j₂)‖ :=
    eventually_of_mem (mem_inf_of_right (mem_principal_self _)) fun y hy => by
      have hylt : y < s₂ := hy.1
      have hy0 : 0 ≤ y := hy.2
      have hyt : y ∈ Icc (0 : ℝ) t :=
        mem_Icc.mpr ⟨hy0, le_trans hylt.le hs₂mem.2⟩
      have hle1 : v y j₂ - u y j₂ - (v s₂ j₂ - u s₂ j₂) ≤ 0 :=
        sub_nonpos.mpr (hglobal y hyt j₂)
      have hyne : y ≠ s₂ := ne_of_lt hylt
      have hposn : (0 : ℝ) < ‖y - s₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne)
      have hsmul : (y - s₂) • (dv s₂ j₂ - du s₂ j₂) = (y - s₂) * (dv s₂ j₂ - du s₂ j₂) :=
        rfl
      have hA : (0 : ℝ) < (y - s₂) * (dv s₂ j₂ - du s₂ j₂) :=
        mul_pos_of_neg_of_neg (by linarith) hDneg
      have he : v y j₂ - u y j₂ - (v s₂ j₂ - u s₂ j₂) -
          (y - s₂) • (dv s₂ j₂ - du s₂ j₂) < 0 := by
        rw [hsmul]; linarith
      have hnorm_ineq : ‖(y - s₂) • (dv s₂ j₂ - du s₂ j₂)‖ ≤
          ‖v y j₂ - u y j₂ - (v s₂ j₂ - u s₂ j₂) - (y - s₂) • (dv s₂ j₂ - du s₂ j₂)‖ := by
        rw [hsmul] at he
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hsmul, abs_of_nonneg hA.le, abs_of_neg he]
        linarith
      calc ‖dv s₂ j₂ - du s₂ j₂‖
          = ‖y - s₂‖⁻¹ * ‖y - s₂‖ * ‖dv s₂ j₂ - du s₂ j₂‖ := by
              rw [inv_mul_cancel₀ (ne_of_gt hposn), one_mul]
        _ = ‖y - s₂‖⁻¹ * ‖(y - s₂) * (dv s₂ j₂ - du s₂ j₂)‖ := by rw [norm_mul, mul_assoc]
        _ = ‖y - s₂‖⁻¹ * ‖(y - s₂) • (dv s₂ j₂ - du s₂ j₂)‖ := by rw [hsmul]
        _ ≤ ‖y - s₂‖⁻¹ *
            ‖v y j₂ - u y j₂ - (v s₂ j₂ - u s₂ j₂) - (y - s₂) • (dv s₂ j₂ - du s₂ j₂)‖ :=
            mul_le_mul_of_nonneg_left hnorm_ineq (inv_nonneg.mpr (le_of_lt hposn))
  have hnD : ‖dv s₂ j₂ - du s₂ j₂‖ ≤ 0 :=
    ge_of_tendsto hratio hlb
  have hD0 : dv s₂ j₂ - du s₂ j₂ = 0 := norm_le_zero_iff.mp hnD
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main :=
  oma_graph_comparison
