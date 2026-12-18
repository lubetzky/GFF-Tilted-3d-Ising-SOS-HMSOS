-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualProjectedSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualBlackSymbol
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualRowSwap

/-! # The pure compensator readout in the projected native field algebra -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix Topology

/-- On the supplied member the order-zero planar tagged rows read the
deterministic residual on the actual retained native grid. The two
receiving orders contribute one half each. -/
theorem physicalT3_uvPlanarResidual_projectedReadout_of_memberReserves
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
    (mSec : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (mSec V) ≃ JetLeg × V)
    (E : Raw) {κ ρ σ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let Γ := torusFirstStepModePeriodLattice T
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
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
    (∀ α : Fin 2 → JetLeg, ¬ InfraredBalancedLabels (fun l => (α l).1) →
      ∀ x, row 0 α x = 0) →
    let proj := ExteriorAlgebra.map (G.projection D 0)
    proj (physicalT3NativeUVReceivingRowPolynomial G D (fun j => row j.1 j.2.1 j.2.2)) =
      proj (bilinearForm G.modes (Matrix.diagonal
        (physicalT3NativePlanarUVResidualDiagonal G O (sourceFastSetup (P.fast i) y)))) := by
  intro O D Γ q g K row hE hMass hHist hBal proj
  let A := Fin 4 × AddChar (Pt ⧸ Γ) ℂ
  let p (a : A) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D)
    (infraredLabelFlavor a.1,a.2)
  let I := coefficientRgRetainedCutoffModes D 0 q
  let B (j : Fin G.modes) : A := (jetBlackLabel (G.grid j).1,(G.grid j).2)
  let W (j : Fin G.modes) : A := (jetWhiteLabel (G.grid j).1,(G.grid j).2)
  let c := physicalT3NativePlanarUVResidualDiagonal G O (sourceFastSetup (P.fast i) y)
  let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
  have hJ : K 0 = J.value := rfl
  have hNorm : ∀ w x, ‖G.flavorTwist D w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun x => by simp [torusFirstStepOrientationCharacter_norm])
  have hSum (n : ℕ) (a : Fin (n+2) → JetLeg) :
      Summable fun t : (Fin (n+1) → Pt) × OrderedFieldRoot =>
        ‖physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 (n+2) a (Fin.cons 0 t.1)‖ := by
    have h := (physicalT3_uvPlanarPureCompensator_pinnedFourier_tendsto_of_childMass
      g E (K 0) hκ hρ hσ hMass hE hHist n a (fun _ => 1) (by simp)).2.1
    refine h.congr fun t => ?_
    dsimp only
    rw [one_mul, physicalT3_uvPlanarTaggedRoot_zero_congr g (U := fun _ => K 0) (V := K) rfl]
  let sym (n : ℕ) (a : Fin (n+2) → A) :=
    finiteVolumeJetRowSymbol Γ row n (Prod.fst ∘ a) (p ∘ a)
  let recp (a : Fin 2 → A) :=
    InfraredReciprocalMomentum (∑ l, infraredPhysicalMomenta D.shell.p
      (Prod.fst ∘ a) (p ∘ a) l)
  have hHigh (n : ℕ) (hn : 0 < n) (a : Fin (n+2) → A) : sym n a = 0 := by
    have hRead := physicalT3_uvPlanarTaggedResidual_rowSymbol_eq_pinnedFourier_of_summable
      g K Γ (G.flavorTwist D) hNorm n (Prod.fst ∘ a) (Prod.snd ∘ a)
      (fun m => hSum n (fun l => ((a l).1,m l)))
    dsimp only at hRead
    refine hRead.trans ?_
    let ψ (x : Fin (n+1) → Pt) := ∏ l,
      finiteVolumeJetChargeCharacter (a l.succ).1 (p (a l.succ)) (x l)
    have hψ (x : Fin (n+1) → Pt) : ‖ψ x‖ = 1 := by
      change ‖∏ l : Fin (n+1), finiteVolumeJetChargeCharacter
        (a l.succ).1 (p (a l.succ)) (x l)‖ = 1
      rw [norm_prod]
      exact Finset.prod_eq_one fun _ _ => Complex.norm_exp_I_mul_ofReal _
    refine Finset.sum_eq_zero fun m _ => ?_
    have hz := physicalT3_uvPlanarResidual_pinnedFourier_eq_zero_of_degree_gt_two
      Q P i y sites window hM mSec ix n (fun l => ((a l).1,m l)) ψ
      hψ E hκ hρ hσ hE hMass hHist hn
    change (∑' t : (Fin (n+1) → Pt) × OrderedFieldRoot, ψ t.1 * physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 (n+2)
      (fun l => ((a l).1,m l)) (Fin.cons 0 t.1)) * _ = 0
    rw [hz, zero_mul]
  have hfB : ∀ w : Fin 2, infraredLabelFlavor (jetBlackLabel w) = w := by
    intro w
    apply Fin.ext
    simp [infraredLabelFlavor, jetBlackLabel]
  have hfW : ∀ w : Fin 2, infraredLabelFlavor (jetWhiteLabel w) = w := by
    intro w
    apply Fin.ext
    change (2*w.val+1)/2 = w.val
    omega
  have hqB (j : Fin G.modes) : p (B j) = q j := by
    simp [B, p, q, hfB, Function.comp_apply]
  have hqW (j : Fin G.modes) : p (W j) = q j := by
    simp [W, p, q, hfW, Function.comp_apply]
  have hBlack (j k : Fin G.modes) (hj : j ∈ I) (hr : recp ![B j,W k]) :
      sym 0 ![B j,W k] = if j = k then c j else 0 := by
    have hq : p ∘ (![B j,W k] : Fin 2 → A) = ![q j,q k] := by
      funext l
      fin_cases l
      · exact hqB j
      · exact hqW k
    have ha : Prod.fst ∘ (![B j,W k] : Fin 2 → A) =
        ![jetBlackLabel (G.grid j).1, jetWhiteLabel (G.grid k).1] := by
      funext l
      fin_cases l <;> rfl
    unfold recp at hr
    unfold sym
    rw [ha,hq] at hr ⊢
    exact physicalT3_uvPlanarResidual_blackFirst_symbol_of_memberReserves
      Q P i y sites window G S hO hSetup hM mSec ix j k E hκ hρ hσ hE hMass hHist hj hr
  have hSwap (a b : A) (hr : recp ![b,a]) : sym 0 ![b,a] = -sym 0 ![a,b] := by
    have hR : InfraredReciprocalMomentum
        (infraredSignedMomentum a.1 (O.shell.p (infraredLabelFlavor a.1) + p a) +
         infraredSignedMomentum b.1 (O.shell.p (infraredLabelFlavor b.1) + p b)) := by
      have hPoints : D.shell.p = O.shell.p := rfl
      simpa [recp, infraredPhysicalMomenta, Fin.sum_univ_two, hPoints, add_comm] using hr
    have h := physicalT3_uvPlanarTaggedResidual_rowSymbol_swap_of_reciprocal
      g K J hJ Γ (G.flavorTwist D) hNorm a.1 b.1 a.2 b.2 (hSum 0) hR
    have hl (a b : A) : Prod.fst ∘ (![a,b] : Fin 2 → A) = ![a.1,b.1] := by
      funext l
      fin_cases l <;> rfl
    have hp (a b : A) : p ∘ (![a,b] : Fin 2 → A) = ![p a,p b] := by
      funext l
      fin_cases l <;> rfl
    simpa only [sym, hl, hp] using h
  have hSwapRec (a b : A) (hr : recp ![a,b]) : recp ![b,a] := by
    simpa [recp, infraredPhysicalMomenta, Fin.sum_univ_two, add_comm] using hr
  have hWhite (j k : Fin G.modes) (hj : j ∈ I) (hr : recp ![W k,B j]) :
      sym 0 ![W k,B j] = -(if j = k then c j else 0) := by
    rw [hSwap _ _ hr, hBlack j k hj (hSwapRec _ _ hr)]
  have hLabel (a : A) :
      (a.1.val % 2 = 0 → a = B (physicalT3UVResidualSlotMode G a)) ∧
      (a.1.val % 2 ≠ 0 → a = W (physicalT3UVResidualSlotMode G a)) := by
    rcases a with ⟨u,χ⟩
    simp only [B,W,physicalT3UVResidualSlotMode,Equiv.apply_symm_apply]
    constructor <;> intro hu <;> refine Prod.ext ?_ rfl <;> apply Fin.ext
    · change u.val = 2 * (u.val / 2)
      omega
    · change u.val = 2 * (u.val / 2) + 1
      omega
  have hSame (a : Fin 2 → A) (h : ((a 0).1.val % 2 = 0) ↔ ((a 1).1.val % 2 = 0)) :
      sym 0 a = 0 := by
    have hb (m : Fin 2 → JetMultiIndex) :
        ¬ InfraredBalancedLabels (fun l => ((a l).1,m l).1) := by
      unfold InfraredBalancedLabels
      change (Finset.univ.filter fun l : Fin 2 => (a l).1.val % 2 = 0).card ≠
        (Finset.univ.filter fun l : Fin 2 => (a l).1.val % 2 = 1).card
      by_cases h0 : (a 0).1.val % 2 = 0
      · have hz (l : Fin 2) : (a l).1.val % 2 = 0 := by
          fin_cases l
          · exact h0
          · exact h.mp h0
        simp [hz]
      · have h1 := mt h.mpr h0
        have h0' : (a 0).1.val % 2 = 1 := by omega
        have h1' : (a 1).1.val % 2 = 1 := by omega
        have ho (l : Fin 2) : (a l).1.val % 2 = 1 := by
          fin_cases l
          · exact h0'
          · exact h1'
        simp [ho]
    simp only [sym, finiteVolumeJetRowSymbol, Function.comp_apply, hBal _ (hb _),
      zero_mul, tsum_zero, Finset.sum_const_zero]
  have hOff (a : Fin 2 → A) (hr : recp a)
      (hI : ∀ l, physicalT3UVResidualSlotMode G (a l) ∈ I)
      (ho : ¬ ∃ j rev, a = physicalT3UVResidualModeWord G j rev) : sym 0 a = 0 := by
    let j := physicalT3UVResidualSlotMode G (a 0)
    let k := physicalT3UVResidualSlotMode G (a 1)
    by_cases h0 : (a 0).1.val % 2 = 0 <;> by_cases h1 : (a 1).1.val % 2 = 0
    · exact hSame a (iff_of_true h0 h1)
    · have ha : a = ![B j, W k] := by
        funext l
        fin_cases l
        · exact (hLabel (a 0)).1 h0
        · exact (hLabel (a 1)).2 h1
      have hjk : j ≠ k := by
        intro h
        apply ho
        refine ⟨j, false, ?_⟩
        change a = ![B j,W j]
        rw [ha,h]
      rw [ha] at hr ⊢
      rw [hBlack j k (hI 0) hr, ite_eq_right hjk]
    · have ha : a = ![W j, B k] := by
        funext l
        fin_cases l
        · exact (hLabel (a 0)).2 h0
        · exact (hLabel (a 1)).1 h1
      have hkj : k ≠ j := by
        intro h
        apply ho
        refine ⟨j, true, ?_⟩
        change a = ![W j,B j]
        rw [ha,h]
      rw [ha] at hr ⊢
      rw [hWhite k j (hI 1) hr, ite_eq_right hkj, neg_zero]
    · exact hSame a (iff_of_false h0 h1)
  have hDiag (j : Fin G.modes) (hj : j ∈ I) (rev : Bool) :
      let a := physicalT3UVResidualModeWord G j rev
      recp a ∧ sym 0 a = if rev then -c j else c j := by
    have hr : recp ![B j,W j] := by
      have hf : Prod.fst ∘ (![B j,W j] : Fin 2 → A) =
          ![jetBlackLabel (G.grid j).1,jetWhiteLabel (G.grid j).1] := by
        funext l
        fin_cases l <;> rfl
      have hq : p ∘ (![B j,W j] : Fin 2 → A) = ![q j,q j] := by
        funext l
        fin_cases l
        · exact hqB j
        · exact hqW j
      have hzero : InfraredReciprocalMomentum (0 : ℝ × ℝ) := ⟨0,0,by ext <;> simp⟩
      unfold recp
      rw [hf,hq,Fin.sum_univ_two]
      simpa only [infraredPhysicalMomenta, Matrix.cons_val_zero, Matrix.cons_val_one,
        hfB, hfW, infraredSignedMomentum, show (jetBlackLabel (G.grid j).1).val % 2 = 0 by
          simp [jetBlackLabel], show (jetWhiteLabel (G.grid j).1).val % 2 ≠ 0 by
          simp [jetWhiteLabel], ite_true, ite_false, add_neg_cancel] using hzero
    cases rev
    · change recp ![B j,W j] ∧ sym 0 ![B j,W j] = c j
      exact ⟨hr, (hBlack j j hj hr).trans (ite_eq_left rfl)⟩
    · have hr' := hSwapRec _ _ hr
      change recp ![W j,B j] ∧ sym 0 ![W j,B j] = -c j
      exact ⟨hr', (hWhite j j hj hr').trans (congrArg Neg.neg (ite_eq_left rfl))⟩
  exact physicalT3_uvReceivingRowPolynomial_project_eq_of_modalSymbols G D _ c hHigh hOff hDiag

end TiltedIsing.Impl.RG.Packet3
