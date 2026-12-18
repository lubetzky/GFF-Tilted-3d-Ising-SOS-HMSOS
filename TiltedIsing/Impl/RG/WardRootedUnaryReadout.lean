-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedWord
public import TiltedIsing.Impl.Reference.LatticeRetainedContraction
import TiltedIsing.Impl.Reference.SquareChartUnaryWick
import TiltedIsing.Impl.Reference.SquareChartUnaryDensity
import TiltedIsing.Impl.Reference.SquareChartUnaryPlacement
import TiltedIsing.Impl.Reference.LabelledRetainedRead
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters Packet7R1 TwoBlock

/-- Each coordinate of the rooted word is the corresponding bounded
position test of the coefficient measure. -/
theorem coord_rootedJetWord (D : AdaptedInfraredCutoffData) (L : ℝ)
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure (Slots f m) ℂ) (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    (basis _).coord u (rootedJetWord D L β dirs U) =
      ∫ᵛ y, nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
        β (fun i => (dirs i).map ![(1,0),(0,1)]) (y ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  simp only [rootedJetWord, map_sum, map_smul, coord_basis, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A unary contraction at a prescribed root retains the exterior
positions and inserts its signed Wick density under their readout. -/
theorem coord_rootedJetWord_retainedContraction (D : AdaptedInfraredCutoffData) (L : ℝ)
    {f k m : ℕ} (keep : Fin k → Fin f)
    (β : Fin k → Bool × Bool) (dirs : Fin k → List (Fin 2))
    (U : VectorMeasure (Slots f m) ℂ) (den : Slots f m → ℂ) (hDen : U.Integrable den)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    (basis _).coord u (rootedJetWord D L β dirs (nativeJetRetainedContraction keep U den)) =
      ∫ᵛ y, nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
        β (fun i => (dirs i).map ![(1,0),(0,1)]) (fun i => y (.inl (keep i))) * den y
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  intro c T a
  rw [coord_rootedJetWord]
  let π (y : Slots f m) : Slots k m := y ∘ Sum.map keep id
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply (Sum.map keep id i)
  obtain ⟨hJ, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) β (fun i => (dirs i).map ![(1,0),(0,1)])
  exact referenceUV_pair_weightedPushforward U den hDen π hπ _
    (hJ.comp (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i : Fin k ⊕ Fin m)))
    B (fun y => hB (y ∘ Sum.inl))

/-- For any balanced retained subset, the absolute unary row pairs to
the native one-vertex Wick term on every coordinate, without a common
translation integration. -/
theorem rootedJetWord_unarySubset_read
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ}
    (hL : 0 < L) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (hDirs : ∀ i, (dirs i).length ≤ 2)
    (K : NativeUnarySubset f) (hK : 0 < K.val.card)
    (hb : firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) K.valᶜ) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) K.valᶜ) .fastBlack) :
    let q := (f-K.val.card)/2
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    ∃ (e : (Fin q ⊕ Fin q) ⊕ Fin K.val.card ≃ Fin f) (ε : ℂ), ‖ε‖ = 1 ∧
      let B (i : Fin q) := e (.inl (.inl i))
      let W (i : Fin q) := e (.inl (.inr i))
      let keep (i : Fin K.val.card) := e (.inr i)
      let den (x : Slots f m) := ε *
        (nativeOrdinaryLabelledPlacementCovariance D g j L
          (fun i => (β (B i)).1) (fun i => (β (W i)).1)
          (fun i => x (.inl (B i))) (fun i => x (.inl (W i)))
          (dirs ∘ B) (dirs ∘ W)).det
      ∀ [Fact (0 < T)] (U : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure U.variation]
        (u : Finset (Fin (4*irDim c L))),
        let V y i := nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map E) (y (.inl i))
        let F y i := nativeOrdinaryFastJet c L T a (β i) ((dirs i).map E) (y (.inl i))
        (basis _).coord u (rootedJetWord D L (β ∘ keep) (dirs ∘ keep)
          (nativeJetLatticeUnaryRow K keep 1 U den)) =
          ∫ᵛ y, (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
            (Matrix.diagonal (nativeReceivingCovariance D g L j))
            (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
              (fun i => if i ∈ K.val then (0, phiGen (V y i)) else (F y i, 0)))))
            ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  intro q c T a E
  obtain ⟨e, b, w, k, -⟩ := nativeSquareUnaryPlacement_of_balanced β K.val hb
  obtain ⟨ε, hε, hWick⟩ := nativeSquareUnarySubset_eq_det D g j L β dirs K.val e b w k
  refine ⟨e, ε, hε, ?_⟩
  intro B W keep den _ U _ u V F
  have hDen : U.Integrable den :=
    (nativeSquareUnaryDensity_integrable_and_le (m := m) D g j hL hz B W
      (fun i => (β (B i)).1) (fun i => (β (W i)).1) (dirs ∘ B) (dirs ∘ W)
      (fun i => hDirs (B i)) (fun i => hDirs (W i)) ε).2 U
  rw [nativeJetLatticeUnaryRow, if_neg hK.ne', one_pow, one_smul,
    coord_rootedJetWord_retainedContraction _ _ _ _ _ _ _ hDen]
  refine congrArg (fun v : Slots f m → ℂ => ∫ᵛ y, v y ∂[ContinuousLinearMap.mul ℝ ℂ; U]) ?_
  funext y
  have hw : gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
      (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
        (fun i => if i ∈ K.val then (0, phiGen (V y i)) else (F y i, 0))) =
      den y • ExteriorAlgebra.ιMulti ℂ K.val.card (fun i => phiGen (V y (keep i))) :=
    hWick (y ∘ Sum.inl)
  rw [hw, map_smul, map_smul, smul_eq_mul]
  have hTest : ((basis _).coord u) (phiEmbed (ExteriorAlgebra.ιMulti ℂ K.val.card
      (fun l => phiGen (V y (keep l))))) =
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) (β ∘ keep)
        (fun i => ((dirs ∘ keep) i).map E) (fun i => y (.inl (keep i))) := by
    unfold nativeOrdinaryLabelledRetainedRead
    rw [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
    congr 2
    funext l
    simp only [Function.comp_apply, V, nativeOrdinaryOccurrenceJet, map_sum, map_smul,
      SiteCluster.phiEmbedGen_phiGen_phiIdx]
  rw [hTest]
  exact mul_comm _ _

end TiltedIsing.Impl.RG.Weak51.WardMerger
