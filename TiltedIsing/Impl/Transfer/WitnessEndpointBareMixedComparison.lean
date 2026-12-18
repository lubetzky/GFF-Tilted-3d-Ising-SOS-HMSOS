-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareMixedBBF
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSignedBBF
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import all TiltedIsing.Impl.Transfer.WitnessEndpointBareSignedBBF
import Mathlib.Tactic

/-! # Signed mixed BBF terms of the actual bare-shell error -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
private theorem chartPolynomial_eq_mixedSiteWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ z, ‖θ z‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let field (x : JetLeg × Q[Γ]) := ExteriorAlgebra.ι ℂ
      (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2)
    let c := finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
      (fun j => (Fintype.card Q[Γ] : ℂ) / ((j + 2).factorial : ℂ)) (d := d)
    finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U =
      ∑ i : FiniteVolumeBBFSiteWordIndex Γ d, c i • (finiteVolumeBBFSiteWord i |>.map field).prod := by
  intro τ field c
  let K := finiteVolumeJetChartDecode Γ κ ρ s U
  let weight (j : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((j + 2).factorial : ℂ)
  have hK : ∀ j (α : Fin (j + 2) → Fin 4), ¬ InfraredBalancedLabels α →
      ∀ (m : Fin (j + 2) → JetMultiIndex) x, K j (fun i => (α i, m i)) x = 0 :=
    fun j α hα m x => (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
      j (fun i => (α i, m i)) hα x
  rw [finiteVolumeBBFGridChartPolynomial, finiteVolumeJetRowPolynomial_eq_siteWords Γ p θ hθ
    (finiteVolumeBBFGridField Γ grid) weight K hK]
  rw [Fintype.sum_sigma]
  symm
  refine Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
    (fun k _ l _ h => Fin.ext h)
    (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) ?_
  intro k _
  simp only [Fintype.sum_prod_type, Finset.smul_sum, ← mul_smul]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : Even (k.val + 2)
  · simp only [finiteVolumeBBFSiteWord, he, ite_true, List.map_ofFn,
      Function.comp_def, c, finiteVolumeBBFSiteWordCoefficient, ExteriorAlgebra.ιMulti_apply]
    rfl
  · have hbal : ¬ InfraredBalancedLabels α := by
      intro hb
      obtain ⟨j, hj⟩ := infraredBalancedLabels_even α hb
      exact he ⟨j, by omega⟩
    have hz := hK k.val α hbal m x
    have hz' : finiteVolumeJetChartDecode Γ κ ρ s U k.val (fun i => (α i, m i)) x = 0 := hz
    simp only [c, finiteVolumeBBFSiteWordCoefficient, hz, hz', zero_mul, mul_zero, zero_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem gridCumulant_mixedBareChart
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ)
    (outQ : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k) (hY : SpatialKernelColourBalanced outQ Y)
    (p : Fin 2 → ℝ × ℝ) (κ ρ s rB rW : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (g : Fin 2 → ℝ × ℝ → ℂ) (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hX : WitnessGridChartBalanced X) (hU : WitnessGridChartBalanced U)
    (root err : Fin (r + 1)) (hne : err ≠ root) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let Q := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW outQ grid p) Y
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ WitnessBareSiteWords k
    let word : I → List (JetLeg × Q[Γ]) :=
      Sum.elim finiteVolumeBBFSiteWord (witnessBareSiteWord outQ)
    let ordinary (D : FiniteVolumeJetChart Γ) : I → ℂ :=
      Sum.elim (finiteVolumeBBFSiteWordCoefficient Γ τ
        (finiteVolumeJetChartDecode Γ κ ρ s D)
        (fun j => (Fintype.card Q[Γ] : ℂ) / ((j + 2).factorial : ℂ))) (fun _ => 0)
    let mark : I → ℂ := Sum.elim (fun _ => 0) (witnessBareSiteCoefficient y rB rW outQ Y)
    let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
    let idx := site.symm ∘ finiteVolumeBBFSiteLeg Γ
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let v (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let Cq := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let E (root err j : Fin (r + 1)) : I → ℂ :=
      if j = root then mark else
      ordinary (if j = err then X - U else if j.val < err.val then X else U)
    let K (u : Fin (r + 1) → I) :=
      let words := word ∘ u
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial Cq (firstTreeInputWordFamily words)
        (black ∘ label) (idx ∘ label) (idx ∘ label) ((R ∘ v) ∘ label)
    gaussianCovarianceJointCumulant C
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod R) ∘
        Function.update (fun j => if j = root then Q else if j.val < err.val then read X else read U)
          err (read (X - U))) =
      ∑ u : Fin (r + 1) → I, (∏ j, E root err j (u j)) • K u := by
  intro Γ τ C Q read I word ordinary mark site idx black v Cq E K
  have hθ (z : ℤ × ℤ) : ‖(torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1 := by
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hτ (w z) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z *
      (torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  let F := firstStepGaussianLinearGeneratorMap
    (fun i j => finiteVolumeBBFGridBlack Γ τ (site i) (grid j))
    (fun i j => finiteVolumeBBFGridWhite Γ τ (site i) (grid j))
  let vec (l : JetLeg × Q[Γ]) := if black l then blackVector (idx l) else whiteVector (idx l)
  let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (vec x))).prod
  have hv (l : JetLeg × Q[Γ]) : F (vec l) = v l := by
    simpa only [F, vec, v, black, decide_eq_true_eq, idx, Function.comp_apply] using
      finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site l
  have hnode (c : I → ℂ) :
      ExteriorAlgebra.map F (∑ i, c i • node i) =
        ∑ i, c i • ((word i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod := by
    simp only [node, map_sum, map_smul, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, hv]
  have hord (D : FiniteVolumeJetChart Γ) (hD : WitnessGridChartBalanced D) :
      ExteriorAlgebra.map F (∑ i, ordinary D i • node i) = read D := by
    rw [hnode, Fintype.sum_sum_type]
    simp only [ordinary, word, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
    exact (chartPolynomial_eq_mixedSiteWords Γ p _ hθ grid κ ρ s hρ hs D hD).symm
  have hmark : ExteriorAlgebra.map F (∑ i, mark i • node i) = Q := by
    rw [hnode, Fintype.sum_sum_type]
    simp only [mark, word, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add]
    exact (witnessBareSiteWords_readout y rB rW outQ grid p Y
      (witnessEndpoint_even_of_colourBalanced outQ Y hY)).symm
  have heven (i : I) : Even (word i).length := by
    rcases i with i | i
    · change Even (finiteVolumeBBFSiteWord i).length
      unfold finiteVolumeBBFSiteWord
      split_ifs with h
      · simpa only [List.length_ofFn] using h
      · simp
    · exact witnessBareSiteWord_even outQ i
  have herror : WitnessGridChartBalanced (X - U) := by
    intro n a ha x
    rw [lp.coeFn_sub, Pi.sub_apply, hX n a ha x, hU n a ha x, sub_zero]
  have hvertex (j : Fin (r + 1)) :
      ExteriorAlgebra.map F (∑ i, E root err j i • node i) =
        Function.update (fun j => if j = root then Q else if j.val < err.val then read X else read U)
          err (read (X - U)) j := by
    by_cases hj : j = root
    · subst j
      simpa only [E, ite_true, Function.update_of_ne (Ne.symm hne)] using hmark
    by_cases he : j = err
    · subst j
      simpa only [E, ite_eq_right hne, ite_true, Function.update_self] using hord (X - U) herror
    by_cases hlt : j.val < err.val
    · simpa only [E, ite_eq_right hj, ite_eq_right he, ite_eq_left hlt, Function.update_of_ne he]
        using hord X hX
    · simpa only [E, ite_eq_right hj, ite_eq_right he, ite_eq_right hlt, Function.update_of_ne he]
        using hord U hU
  have hBBF := witnessEndpoint_gridCumulant_eq_mixedBBF Γ τ hτ g grid site R word
    (E root err) black idx idx heven
  change gaussianCovarianceJointCumulant C (fun j =>
    ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod R)
      (ExteriorAlgebra.map F (∑ i, E root err j i • node i))) = _ at hBBF
  simp only [hvertex] at hBBF
  refine hBBF.trans ?_
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  dsimp only [K]
  congr 1
  funext j
  exact congrArg R (hv _)

private theorem mixedBareBBF_groupMarked
    {O M L E : Type*} [Fintype O] [Fintype M] [DecidableEq L] [AddCommMonoid E] [Module ℂ E]
    {r : ℕ} (root : Fin (r + 1)) (word : O ⊕ M → L)
    (ordinary : Fin (r + 1) → O ⊕ M → ℂ) (marked : M → ℂ)
    (K : (Fin (r + 1) → L) → E) :
    (∑ u : Fin (r + 1) → O ⊕ M,
      (∏ i, if i = root then Sum.elim (fun _ => 0) marked (u i) else ordinary i (u i)) •
        K (word ∘ u)) =
    ∑ u : Fin r → O ⊕ M, ∑ z ∈ Finset.univ.image (word ∘ Sum.inr),
      ((∑ v : M, if word (.inr v) = z then marked v else 0) *
        ∏ i, ordinary (root.succAbove i) (u i)) • K (root.insertNth z (word ∘ u)) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (r + 1) => O ⊕ M) root
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have hterm (v : O ⊕ M) :
      let t := e (v, u)
      (∏ i, if i = root then Sum.elim (fun _ => 0) marked (t i) else ordinary i (t i)) •
          K (word ∘ t) =
      (Sum.elim (fun _ => 0) marked v * ∏ i, ordinary (root.succAbove i) (u i)) •
          K (root.insertNth (word v) (word ∘ u)) := by
    have hw : word ∘ root.insertNth v u = root.insertNth (word v) (word ∘ u) := by
      funext i
      induction i using root.succAboveCases <;> simp
    change (∏ i, if i = root then Sum.elim (fun _ => 0) marked
      (@Fin.insertNth r (fun _ => O ⊕ M) root v u i)
      else ordinary i (@Fin.insertNth r (fun _ => O ⊕ M) root v u i)) •
        K (word ∘ root.insertNth v u) = _
    rw [hw, Fin.prod_univ_succAbove _ root]
    simp only [Fin.insertNth_apply_same, Fin.succAbove_ne, ite_false, ite_true,
      Fin.insertNth_apply_succAbove]
  simp only [hterm, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, zero_smul,
    Finset.sum_const_zero, zero_add]
  let H (z : L) : E := (∏ i, ordinary (root.succAbove i) (u i)) •
    K (root.insertNth z (word ∘ u))
  let f (v : M) := marked v • H (word (.inr v))
  calc
    _ = ∑ v, f v := by simp only [f, H, smul_smul]
    _ = ∑ z ∈ Finset.univ.image (word ∘ Sum.inr),
        ∑ v ∈ Finset.univ.filter (fun v : M => word (.inr v) = z), f v :=
      (Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem _ hv) f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [← Finset.sum_filter, ← smul_smul, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro v hv
      simp only [f, H, (Finset.mem_filter.mp hv).2]

set_option backward.isDefEq.respectTransparency false in
/-- At each order of the actual compensated bare shell, the marked
difference is a signed BBF sum with a spatial insertion at the root,
one ordinary chart error, and the physical or periodized chart at the
other vertices. The signed root coefficients are grouped by their ordered
word before estimating the root mass. The outgoing projection and scalar sector are those of
the actual shell (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem LastModeMovingCoordinates.bareMarkedLogOrder_sub_periodized_eq_groupedMixedBBF_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {ξ : Ξ} {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (cut : TorusFirstStepCutoff) (c : ℝ) {n k d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (outQ : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k) (hY : SpatialKernelColourBalanced outQ Y) (r : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (terms : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hbulk : M.bulk.initialInteraction.FiniteAt κ ρ (infraredScale M.infrared.shell 0)) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let phase (a : Fin 4) :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹
        else τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    let hphase (m : ℕ) (a : Fin (m + 2) → JetLeg) (j : Fin (m + 1)) (γ : Γ) :
        ‖phase (a j.succ).1 γ‖ = 1 := by
      have hs (ω : Fin 2) (z : ℤ × ℤ) : ‖τ ω z‖ = 1 := by
        change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ω) (p ω) z *
          (torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1
        rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm,
          inv_one, mul_one]
        exact Complex.norm_exp_I_mul_ofReal _
      dsimp only [phase, AddChar.compAddMonoidHom_apply]
      split_ifs
      · rw [AddChar.inv_apply', norm_inv, hs, inv_one]
      · exact hs _ _
    let s := infraredScale M.infrared.shell 0
    let hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
    let U := M.bulk.initialInteraction.periodizedChart Γ (fun _ a j => phase (a j.succ).1)
      hphase κ ρ s hκ hρ hs hbulk
    let W := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let φ := lastModeSpatialGridMap y (c / rW) (c * rW) out grid p
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    let Z := ∑' l, terms l
    (∀ A, Summable (fun l => ‖(monomialBasis n).coord A (log l)‖)) →
    WitnessGridChartBalanced Z →
    (read Z = ∑' l, ExteriorAlgebra.map φ
      (log (l + 1) - grassmannScalarPart n (log (l + 1)) • 1)) →
    let X := Z + lastMode_compensatingChart Γ τ κ ρ s M.physical
    let L := ∑' l, log l
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let V := ExteriorAlgebra.map φ
      (L - grassmannScalarPart n L • 1) + bilinearForm d (Matrix.diagonal a)
    let Q := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW outQ grid p) Y
    let g := criticalMatchingShell (criticalHalfCutoff M.infrared)
      (adaptedInfraredCutoff M.infrared 0) false
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let q (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := Finset.univ.filter (fun i => adaptedInfraredCutoff M.infrared j (q i) ≠ 0)
    let R := finiteVolumeActiveModeProjection (active 1)
    let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ WitnessBareSiteWords k
    let word : I → List (JetLeg × Q[Γ]) :=
      Sum.elim finiteVolumeBBFSiteWord (witnessBareSiteWord outQ)
    let ordinary (D : FiniteVolumeJetChart Γ) : I → ℂ :=
      Sum.elim (finiteVolumeBBFSiteWordCoefficient Γ τ
        (finiteVolumeJetChartDecode Γ κ ρ s D)
        (fun j => (Fintype.card Q[Γ] : ℂ) / ((j + 2).factorial : ℂ))) (fun _ => 0)
    let mark := witnessBareSiteCoefficient y rB rW outQ Y
    let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
    let idx := site.symm ∘ finiteVolumeBBFSiteLeg Γ
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let v (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let Cq := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let E (err j : Fin (r + 1)) : I → ℂ :=
      ordinary (if j = err then X - U else if j.val < err.val then X else U)
    let K (words : Fin (r + 1) → List (JetLeg × Q[Γ])) :=
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial Cq (firstTreeInputWordFamily words)
        (black ∘ label) (idx ∘ label) (idx ∘ label) ((R ∘ v) ∘ label)
    HasDerivAt (fun t : ℂ => ExteriorAlgebra.map R
      (finiteVolumeBBFGridLogCoefficient C LinearMap.id (V + t • Q) (r + 1) -
        finiteVolumeBBFGridLogCoefficient C LinearMap.id (W + t • Q) (r + 1)))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ root : Fin (r + 1), ∑ err : Fin (r + 1),
        if err = root then 0 else
          ∑ u : Fin r → I, ∑ z ∈ Finset.univ.image (witnessBareSiteWord outQ),
            ((∑ v : WitnessBareSiteWords k, if witnessBareSiteWord outQ v = z then mark v else 0) *
              ∏ j, E err (root.succAbove j) (u j)) • K (root.insertNth z (word ∘ u))) 0 := by
  intro Γ p τ phase hphase s hs U W rB rW log φ read Z hlog hZ hread X L a V Q g C q active R
    I word ordinary mark site idx black v Cq E K
  obtain ⟨hX, _, _⟩ :=
    S.matchedOuterChart_activeExponents_of_summable M hT hP hχ cut c out grid κ ρ hρ
      terms hlog hZ hread
  have hU := witnessGridChart_periodizedChart_balanced M.bulk.initialInteraction Γ
    (fun _ a j => phase (a j.succ).1) hphase κ ρ s hκ hρ hs hbulk
  have hderiv :=
    S.bareMarkedLogOrder_sub_periodized_of_summable M hT hP hχ cut c out outQ grid Y r
      hκ hρ terms hbulk hlog hZ hread
  refine hderiv.congr_deriv (congrArg (fun A : Algebra d => (((r + 1).factorial : ℂ)⁻¹) • A) ?_)
  apply Finset.sum_congr rfl
  intro root _
  apply Finset.sum_congr rfl
  intro err _
  by_cases hne : err = root
  · simp only [hne, ite_true]
  rw [ite_eq_right hne, ite_eq_right hne]
  refine (gridCumulant_mixedBareChart y outQ grid Y hY p κ ρ s rB rW hρ hs
    g R X U hX hU root err hne).trans ?_
  refine Eq.trans ?_ (mixedBareBBF_groupMarked root word (E err) mark K)
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = root <;> simp only [hj, ite_true, ite_false] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- With one marked input and the same periodized chart at every other
vertex, the nonlinear shell derivative has the signed grouped BBF
expansion at the active Fourier fields (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_barePeriodizedLogOrder_hasDerivAt_grouped
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k) (hY : SpatialKernelColourBalanced out Y)
    (p : Fin 2 → ℝ × ℝ) (κ ρ s rB rW : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (g : Fin 2 → ℝ × ℝ → ℂ) (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let Q := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p) Y
    let W := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ WitnessBareSiteWords k
    let word : I → List (JetLeg × Q[Γ]) :=
      Sum.elim finiteVolumeBBFSiteWord (witnessBareSiteWord out)
    let ordinary : I → ℂ :=
      Sum.elim (finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
        (fun j => (Fintype.card Q[Γ] : ℂ) / ((j + 2).factorial : ℂ))) (fun _ => 0)
    let marked := witnessBareSiteCoefficient y rB rW out Y
    let site := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)
    let idx := site ∘ finiteVolumeBBFSiteLeg Γ
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let v (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let Cq := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site.symm i) (site.symm j)
    let K (words : Fin (r + 2) → List (JetLeg × Q[Γ])) :=
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial Cq (firstTreeInputWordFamily words)
        (black ∘ label) (idx ∘ label) (idx ∘ label) ((R ∘ v) ∘ label)
    HasDerivAt (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C R (W + t • Q) (r + 2))
      (((r + 2).factorial : ℂ)⁻¹ •
        ∑ root : Fin (r + 2), ∑ u : Fin (r + 1) → I,
          ∑ z ∈ Finset.univ.image (witnessBareSiteWord out),
            ((∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = z then marked j else 0) *
              ∏ i, ordinary (u i)) • K (root.insertNth z (word ∘ u))) 0 := by
  intro Γ τ C Q W I word ordinary marked site idx black v Cq K
  have hzero : WitnessGridChartBalanced (0 : FiniteVolumeJetChart Γ) :=
    fun _ _ _ _ => rfl
  have h := witnessEndpoint_shellGridLogOrder_hasDerivAt C R W Q (r + 1)
  dsimp only at h
  refine h.congr_deriv (congrArg (fun A : Algebra d => (((r + 2).factorial : ℂ)⁻¹) • A) ?_)
  refine Finset.sum_congr rfl fun root _ => ?_
  let err := root.succAbove (Fin.last r)
  have hne : err ≠ root := Fin.succAbove_ne root _
  have hle (i : Fin (r + 2)) (hi : i ≠ root) : i ≤ err := by
    by_cases hroot : root = Fin.last (r + 1)
    · subst root
      simp only [err, Fin.succAbove_last_apply]
      have hh := Fin.lt_last_iff_ne_last.mpr hi
      exact Fin.le_iff_val_le_val.mpr (by simpa using Nat.le_of_lt_succ hh)
    · simp only [err, Fin.succAbove_ne_last_last hroot]
      exact Fin.le_last i
  let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
  have harg : Function.update (fun _ => W) root Q =
      Function.update (fun i => if i = root then Q else if i.val < err.val then read U else read 0)
        err (read (U - 0)) := by
    funext i
    by_cases hi : i = root
    · subst i
      simp only [Function.update_self, Function.update_of_ne hne.symm, ite_true]
    by_cases he : i = err
    · subst i
      simp only [Function.update_of_ne hne, Function.update_self, sub_zero, W, read]
    have hlt : i < err := lt_of_le_of_ne (hle i hi) he
    simp only [Function.update_of_ne hi, Function.update_of_ne he,
      ite_eq_right hi, ite_eq_left (show i.val < err.val from hlt), W, read]
  have hchart := gridCumulant_mixedBareChart y out grid Y hY p κ ρ s rB rW hρ hs
    g R U 0 hU hzero root err hne
  change gaussianCovarianceJointCumulant C
    (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod R) ∘
      Function.update (fun _ => W) root Q) = _
  rw [harg, hchart]
  refine Eq.trans ?_ (mixedBareBBF_groupMarked root word (fun _ => ordinary) marked K)
  refine Finset.sum_congr rfl fun u _ => ?_
  apply congrArg (fun a : ℂ => a • K (word ∘ u))
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = root
  · simp only [ite_eq_left hi]
    rfl
  by_cases he : i = err
  · simp only [ite_eq_right hi, ite_eq_left he, sub_zero]
    rfl
  have hlt : i < err := lt_of_le_of_ne (hle i hi) he
  simp only [ite_eq_right hi, ite_eq_right he, ite_eq_left (show i.val < err.val from hlt)]
  rfl

end TiltedIsing.Impl.Transfer
