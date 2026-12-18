-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionFourierLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualModalColumn

/-! # Black-first pinned residual at a retained native mode -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix Topology

/-- At a retained grid mode, the black-first pinned Fourier sum of the
actual primitive-zero histories reads the deterministic planar residual,
with the full white jet factors and the original shifted momentum. -/
theorem physicalT3_uvPlanarResidual_blackPinned_mode_eq_of_memberReserves
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord) (window : Finset HexVertex)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist)
    (hO : S2PhysicalChart S.family S.member (P.O i y))
    (hSetup : sourceFastSetup S.family S.member = sourceFastSetup (P.fast i) y)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) (P.O i y) M)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    (j : Fin G.modes) (E : Raw) {κ ρ σ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let Γ := torusFirstStepModePeriodLattice T
    let q (A : AdaptedInfraredCutoffData) :=
      finiteVolumeBBFGridMomentum Γ (G.flavorTwist A) ∘ G.grid
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
    let w := (G.grid j).1
    let a (d : JetMultiIndex) : Fin 2 → JetLeg :=
      ![(jetBlackLabel w,JetMultiIndex.zero),(jetWhiteLabel w,d)]
    let ψ (x : Fin 1 → Pt) :=
      Complex.exp (Complex.I * (momentumPairing (q O j) (rgIntegerDisplacement (-x 0)) : ℂ))
    (∀ n α x, ‖K 0 n α x‖ ≤ ‖E n α x‖) →
    Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ σ u.1 u.2) →
    (∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
      (π : Equiv.Perm (Fin d.external)), Summable (fun u =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ π) (x ∘ π) u‖)) →
    j ∈ coefficientRgRetainedCutoffModes D 0 (q D) →
    (∑ d : JetMultiIndex, jetLegMultiplier (jetWhiteLabel w) d (q O j) *
      (∑' u : (Fin 1 → Pt) × OrderedFieldRoot,
        ψ u.1 * physicalT3NativeUVPlanarTaggedRoot g K 0 u.2 2 (a d) (Fin.cons 0 u.1))) =
      physicalT3NativePlanarUVResidualDiagonal G O (sourceFastSetup (P.fast i) y) j := by
  intro O D Γ q g K w a ψ hE hMass hHist hRetain
  let setup := sourceFastSetup (P.fast i) y
  let C (V : Finset Pt) := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
  let J (V : Finset Pt) := vacuumPlanarSpatial_windowCompensator setup V (ix V)
  let H (V : Finset Pt) := (C V * (1 + (J V).transpose * C V)⁻¹).transpose
  let R (V : Finset Pt) := J V - J V * H V * J V
  let φ (V : Finset Pt) (k : Fin (m V)) :=
    (vacuumPlanarSpatial_gridEmit G O V (ix V) (whiteVector k)) ⟨G.modes+j.val, by omega⟩
  let A (V : Finset Pt) (hp : (0 : Pt) ∈ V) (x : V) (d : JetMultiIndex) :=
    R V ((ix V).symm ((jetBlackLabel w, JetMultiIndex.zero), ⟨0,hp⟩))
      ((ix V).symm ((jetWhiteLabel w,d),x))
  let result (d : JetMultiIndex) (V : Finset Pt) := if hp : (0 : Pt) ∈ V then
    ∑ x : V, ψ (fun _ => x.val) * A V hp x d else 0
  let limit (d : JetMultiIndex) := ∑' u : (Fin 1 → Pt) × OrderedFieldRoot,
    ψ u.1 * physicalT3NativeUVPlanarTaggedRoot g K 0 u.2 2 (a d) (Fin.cons 0 u.1)
  have hψ (x : Fin 1 → Pt) : ‖ψ x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hBlack : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hWhite : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have hLimit (d : JetMultiIndex) : Tendsto (result d) atTop (𝓝 (limit d)) := by
    have h := physicalT3_uvPlanarResidualSection_pinnedFourier_tendsto_of_memberReserves
      Q P i y sites window hM m ix 0 (a d) ψ hψ E hκ hρ hσ hE hMass hHist
    dsimp only at h
    simp only [uvFieldResidualSectionPinnedFourierTest] at h
    refine h.congr' (Eventually.of_forall fun V => ?_)
    by_cases hp : (0 : Pt) ∈ V
    · rw [dite_eq_left hp, show result d V = ∑ x : V, ψ (fun _ => x.val) * A V hp x d
        from dite_eq_left hp]
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) V)
      intro x
      have hw : (fun l => ((a d) l, @Fin.cons 1 (fun _ => ↥V) ⟨0,hp⟩ x l)) =
          ![((jetBlackLabel w,JetMultiIndex.zero), (⟨0,hp⟩ : V)),
            ((jetWhiteLabel w,d), x 0)] := by
        funext l
        fin_cases l <;> rfl
      rw [hw, uvFieldResidualSection_test_bilinearForm_black_white _ _ _ hBlack hWhite]
      congr 1
    · rw [dite_eq_right hp]
      simp only [result, dite_eq_right hp]
  have hSum := tendsto_finsetSum (Finset.univ : Finset JetMultiIndex)
    (fun d _ => (hLimit d).const_mul (jetLegMultiplier (jetWhiteLabel w) d (q O j)))
  have hPhysical :
      Tendsto (fun V : Finset Pt => if hp : (0 : Pt) ∈ V then
        (R V *ᵥ φ V) ((ix V).symm ((jetBlackLabel w,JetMultiIndex.zero),⟨0,hp⟩))
        else 0) atTop (𝓝 (physicalT3NativePlanarUVResidualDiagonal G O setup j)) := by
    have hM' : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M :=
      hSetup.symm ▸ hM
    have h := physicalT3_nativeUVPlanarPinnedResidual_tendsto_of_memberReserves G S O hO hM' m ix j
    dsimp only at h
    have hKeep : j ∈ coefficientRgRetainedCutoffModes (physicalNativeShellChart
        (movingNativeChart O)) 0 (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
          (G.flavorTwist (physicalNativeShellChart (movingNativeChart O))) ∘ G.grid) := hRetain
    simpa only [hSetup, ite_eq_left hKeep] using h
  apply tendsto_nhds_unique hSum
  refine hPhysical.congr' (Eventually.of_forall fun V => ?_)
  by_cases hp : (0 : Pt) ∈ V
  · rw [dite_eq_left hp]
    rw [← physicalT3_uvResidualSection_blackPinned_whiteMode_eq_mulVec G O setup V (ix V)
      ⟨0,hp⟩ j (H V)]
    simp only [result, dite_eq_left hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v _ => ?_
    change A V hp v d * (jetLegMultiplier (jetWhiteLabel w) d (q O j) * ψ (fun _ => v.val)) =
      jetLegMultiplier (jetWhiteLabel w) d (q O j) * (ψ (fun _ => v.val) * A V hp v d)
    ring
  · simp only [result, dite_eq_right hp, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3
