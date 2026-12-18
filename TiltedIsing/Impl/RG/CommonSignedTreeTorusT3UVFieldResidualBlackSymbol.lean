-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualBlackMode
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualDegree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualTaggedSymbol

/-! # Black-first symbols of the actual planar compensator -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix Topology

/-- On the actual shifted grid, the black-first quadratic symbol has
no cross-flavour part and agrees with the deterministic residual on
every retained diagonal. This includes the derivative sum at both legs. -/
theorem physicalT3_uvPlanarResidual_blackFirst_symbol_of_memberReserves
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
    (j k : Fin G.modes) (E : Raw) {κ ρ σ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let Γ := torusFirstStepModePeriodLattice T
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
    let α : Fin 2 → Fin 4 := ![jetBlackLabel (G.grid j).1, jetWhiteLabel (G.grid k).1]
    let c : Fin 2 → AddChar (Pt ⧸ Γ) ℂ := ![(G.grid j).2, (G.grid k).2]
    let row (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+1) → Pt ⧸ Γ) :=
      ∑' u : (Fin (n+1) → Γ) × OrderedFieldRoot,
        (∏ l, finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (a l.succ).1 (u.1 l)) *
          physicalT3NativeUVPlanarTaggedRoot g K 0 u.2 (n+2) a
            (Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (x,u.1)))
    (∀ n α x, ‖K 0 n α x‖ ≤ ‖E n α x‖) →
    Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ σ u.1 u.2) →
    (∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
      (π : Equiv.Perm (Fin d.external)), Summable (fun u =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ π) (x ∘ π) u‖)) →
    j ∈ coefficientRgRetainedCutoffModes D 0 q →
    InfraredReciprocalMomentum (∑ l, infraredPhysicalMomenta D.shell.p α (![q j,q k]) l) →
    finiteVolumeJetRowSymbol Γ row 0 α ![q j,q k] =
      if j = k then physicalT3NativePlanarUVResidualDiagonal G O
        (sourceFastSetup (P.fast i) y) j else 0 := by
  intro O D Γ q g K α c row hE hMass hHist hKeep hRec
  let w := (G.grid j).1
  let v := (G.grid k).1
  let ψ (x : Fin 1 → Pt) :=
    Complex.exp (Complex.I * (momentumPairing (q k) (rgIntegerDisplacement (-x 0)) : ℂ))
  have hψ (x : Fin 1 → Pt) : ‖ψ x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hfB : ∀ w : Fin 2, infraredLabelFlavor (jetBlackLabel w) = w := by
    intro w
    apply Fin.ext
    simp [infraredLabelFlavor, jetBlackLabel]
  have hfW : ∀ w : Fin 2, infraredLabelFlavor (jetWhiteLabel w) = w := by
    intro w
    apply Fin.ext
    change (2*w.val+1)/2 = w.val
    omega
  have hGrid : (fun l => finiteVolumeBBFGridMomentum Γ (G.flavorTwist D)
      (infraredLabelFlavor (α l), c l)) = ![q j,q k] := by
    funext l
    fin_cases l <;> simp [α, c, q, hfB, hfW, Function.comp_apply, Prod.eta]
  have hWave (x : Fin 1 → Pt) :
      (∏ l : Fin 1, finiteVolumeJetChargeCharacter (α l.succ)
        ((![q j,q k] : Fin 2 → ℝ × ℝ) l.succ) (x l)) = ψ x := by
    rw [Fin.prod_univ_one]
    change finiteVolumeJetChargeCharacter (jetWhiteLabel v) (q k) (x 0) = ψ x
    change Complex.exp _ = Complex.exp _
    congr 1
    simp [ψ, jetLabelSign, jetWhiteLabel, rgIntegerDisplacement, momentumPairing]
    ring
  have hSumm (a : Fin 2 → JetLeg) :
      Summable fun t : (Fin 1 → Pt) × OrderedFieldRoot =>
        ‖physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2 a (Fin.cons 0 t.1)‖ := by
    have h := (physicalT3_uvPlanarPureCompensator_pinnedFourier_tendsto_of_childMass
      g E (K 0) hκ hρ hσ hMass hE hHist 0 a (fun _ => 1) (by simp)).2.1
    refine h.congr fun t => ?_
    dsimp only
    rw [one_mul, physicalT3_uvPlanarTaggedRoot_zero_congr g (U := fun _ => K 0) (V := K) rfl]
  have hNorm : ∀ w x, ‖G.flavorTwist D w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun x => by simp [torusFirstStepOrientationCharacter_norm])
  have h := physicalT3_uvPlanarTaggedResidual_rowSymbol_eq_pinnedFourier_of_summable
    g K Γ (G.flavorTwist D) hNorm 0 α c (fun a => hSumm (fun l => (α l, a l)))
  dsimp only at h
  rw [hGrid] at h
  rw [h]
  let B (e d : JetMultiIndex) := ∑' t : (Fin 1 → Pt) × OrderedFieldRoot,
    ψ t.1 * physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2
      ![(jetBlackLabel w,e),(jetWhiteLabel v,d)] (Fin.cons 0 t.1)
  have hBad e d (hb : w ≠ v ∨ e ≠ JetMultiIndex.zero) : B e d = 0 :=
    physicalT3_uvPlanarResidual_pinnedFourier_eq_zero_of_flavor_ne_or_blackJet_ne_zero
      Q P i y sites window hM m ix w v e d ψ hb hψ E hκ hρ hσ hE hMass hHist
  let e : (Fin 2 → JetMultiIndex) ≃ JetMultiIndex × JetMultiIndex :=
    (Fin.consEquiv (fun _ : Fin 2 => JetMultiIndex)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) _))
  have hTerms : (∑ a : Fin 2 → JetMultiIndex,
      (∑' t : (Fin 1 → Pt) × OrderedFieldRoot,
        (∏ l : Fin 1, finiteVolumeJetChargeCharacter (α l.succ)
          (finiteVolumeBBFGridMomentum Γ (G.flavorTwist D)
            (infraredLabelFlavor (α l.succ),c l.succ)) (t.1 l)) *
          physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2 (fun l => (α l,a l)) (Fin.cons 0 t.1)) *
        jetWordMultiplier α a ![q j,q k]) =
      ∑ a : JetMultiIndex × JetMultiIndex, B a.1 a.2 *
        (jetLegMultiplier (jetBlackLabel w) a.1 (q j) *
         jetLegMultiplier (jetWhiteLabel v) a.2 (q k)) := by
    apply Fintype.sum_equiv e
    intro a
    have ha : (fun l => (α l,a l)) = ![(jetBlackLabel w,a 0),(jetWhiteLabel v,a 1)] := by
      funext l
      fin_cases l <;> rfl
    have hGridAt (l : Fin 2) := congrFun hGrid l
    simp only [hGridAt, hWave]
    rw [ha, jetWordMultiplier, Fin.prod_univ_two]
    rfl
  rw [hTerms, Fintype.sum_prod_type]
  by_cases hv : w = v
  · have hChars : (G.grid j).2 = (G.grid k).2 := by
      apply (physicalT3_uvPlanarResidual_sameFlavor_reciprocal_iff Γ D.shell.p
        (torusFirstStepOrientationCharacter G.twist)⁻¹
        (fun x => by simp [torusFirstStepOrientationCharacter_norm]) w
        (G.grid j).2 (G.grid k).2).mp
      have hReplace : α = ![jetBlackLabel w, jetWhiteLabel w] := by
        change ![jetBlackLabel w, jetWhiteLabel v] = _
        rw [hv]
      rw [hReplace] at hGrid hRec
      rw [← hGrid] at hRec
      exact hRec
    have hjk : j = k := G.grid.injective (Prod.ext hv hChars)
    subst k
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single JetMultiIndex.zero]
    · simp only [jetLegMultiplier_zero, one_mul]
      simp_rw [mul_comm (B JetMultiIndex.zero _)]
      exact physicalT3_uvPlanarResidual_blackPinned_mode_eq_of_memberReserves
        Q P i y sites window G S hO hSetup hM m ix j E hκ hρ hσ hE hMass hHist hKeep
    · intro a _ ha
      simp only [hBad _ _ (Or.inr ha), zero_mul, Finset.sum_const_zero]
    · simp
  · rw [ite_eq_right (fun h => hv (congrArg (fun j => (G.grid j).1) h))]
    simp only [hBad _ _ (Or.inl hv), zero_mul, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3
