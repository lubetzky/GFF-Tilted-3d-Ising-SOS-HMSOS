-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSourcedReceiving
public import TiltedIsing.Impl.RG.RouteBReferenceSingletonReanchor
public import TiltedIsing.Impl.RG.RouteBReferencePreparedNeutralFlavour
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingSymbol
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlanePairing
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorSource
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
import all TiltedIsing.Impl.RG.RouteBReferenceRestoredReceivingInvariant
import TiltedIsing.Impl.RG.RouteBReferenceSampling
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarRawAlternation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory

/-! # Fourier readout of the singleton contact coordinates -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 Packet3.PhysicalT3Successor TiltedIsing.Impl.Reference
open scoped BigOperators ENNReal

/-- The prescribed singleton contact occupies the one all-zero tuple
of the field-pinned sum. It contributes its coefficient at every
field momentum and every source transfer in the ordered bilinear. -/
theorem packet9RouteB_singletonContact_hasSum
    (col : Fin 3) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (i j : Fin 2) (p : Fin 2 → ℝ × ℝ) (η : ℝ × ℝ) :
    let s := nativeUVC3LatticeSlots 2 1 (by decide)
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    HasSum (fun y : (Fin 2 → JetMultiIndex) × RGAnchoredPositionTuple 2 =>
      let x := y.2.val ∘ s.symm
      let e : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr 0)), col)
      sourceLocal e (l e) 2 (fun k => (α k,y.1 k)) (x ∘ Sum.inl) *
        (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
          o4WardSamplingPhase η (rgIntegerDisplacement (x (.inr 0))))
      (l (0,col) i j) := by
  classical
  intro s α
  let o : (Fin 2 → JetMultiIndex) × RGAnchoredPositionTuple 2 :=
    (fun _ => JetMultiIndex.zero, ⟨0,rfl⟩)
  have ho : HasSum (fun y => if y = o then l (0,col) i j else 0) (l (0,col) i j) := hasSum_ite_eq _ _
  refine ho.congr_fun fun y => ?_
  let x := y.2.val ∘ s.symm
  let e : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr 0)), col)
  let u : Fin 2 → Pt := fun k => x (.inl k) - anchor e
  have hLocal :
      sourceLocal e (l e) 2 (fun k => (α k,y.1 k)) (x ∘ Sum.inl) =
        if y.1 = (fun _ => JetMultiIndex.zero) ∧ u = 0 then l e i j else 0 := by
    rw [← singletonSourceLocal_ordered e (l e) i j y.1 u]
    have hx : (fun k => u k + anchor e) = x ∘ Sum.inl := by
      funext k
      exact sub_add_cancel _ _
    rw [bilinear, hx]
  have hAnchor : anchor e = x (.inr 0) := by
    simp [e, anchor, firstTreePlanarOccurrence, Lozenge.blackVertex, selectedPatchFourierCoord]
  have hRoot : x (.inl (0 : Fin 2)) = 0 := by
    have hs : s 0 = .inl (0 : Fin 2) := nativeUVC3LatticeSlots_zero 2 1 (by decide)
    change y.2.val (s.symm (.inl 0)) = (0,0)
    rw [← hs, Equiv.symm_apply_apply]
    exact y.2.property
  have hSupport : (y.1 = (fun _ => JetMultiIndex.zero) ∧ u = 0) ↔ y = o := by
    constructor
    · rintro ⟨hy,hU⟩
      have hField (k : Fin 2) : x (.inl k) = anchor e :=
        sub_eq_zero.mp (congrFun hU k)
      have hE : anchor e = 0 := (hField 0).symm.trans hRoot
      have hX (k : Fin 2 ⊕ Fin 1) : x k = 0 := by
        cases k with
        | inl k => exact (hField k).trans hE
        | inr k =>
          rw [Subsingleton.elim k 0]
          exact hAnchor.symm.trans hE
      refine Prod.ext hy (Subtype.ext (funext fun k => ?_))
      change y.2.val k = (0 : Pt)
      simpa only [x, Function.comp_apply, Equiv.symm_apply_apply] using hX (s k)
    · intro hy
      subst y
      exact ⟨rfl, by simp [u, hAnchor, x, o, Pi.zero_def]⟩
  change sourceLocal e (l e) 2 (fun k => (α k,y.1 k)) (x ∘ Sum.inl) * _ * _ = _
  rw [hLocal]
  simp only [hSupport]
  by_cases hy : y = o
  · subst y
    simp [e, x, o, selectedPatchFourierCoord, jetSymbolPhase, momentumPairing,
      jetWordMultiplier, jetLegMultiplier_zero, o4WardSamplingPhase, rgIntegerDisplacement]
    rfl
  · simp [hy]

/-- The complete singleton bilinear sum at the receiving shell is the
normalized remainder sum plus the prescribed contact at the origin. -/
theorem packet9RouteB_sourcePrepared_singleton_hasSum_of_remainder
    {D : KernelChart} (Q : Item5PrimitivePrefix D) (k : ℕ)
    (col : Fin 3) (i j : Fin 2) (p : Fin 2 → ℝ × ℝ) (η : ℝ × ℝ) (v : ℂ) :
    let I := (Fin 2 → JetMultiIndex) × RGAnchoredPositionTuple 2
    let s := nativeUVC3LatticeSlots 2 1 (by decide)
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    let x (y : I) := y.2.val ∘ s.symm
    let e (y : I) : CoefficientRgEdge := (selectedPatchFourierCoord (x y (.inr 0)), col)
    let phase (y : I) :=
      jetSymbolPhase α p (x y ∘ Sum.inl) * jetWordMultiplier α y.1 p
    let transfer (y : I) := o4WardSamplingPhase η (rgIntegerDisplacement (x y (.inr 0)))
    HasSum (fun y : I =>
      D.sourceR (k+1) (e y) (orderedField (Q.paired k) (Q.sourcePrepared k) [e y])
        2 (fun l => (α l,y.1 l)) (x y ∘ Sum.inl) * phase y * transfer y) v →
    HasSum (fun y : I =>
      Q.sourcePrepared (k+1) [e y] 2 (fun l => (α l,y.1 l)) (x y ∘ Sum.inl) *
        phase y * transfer y)
      ((1 + (Q.history (k+1)).2)⁻¹ * v + Q.source (k+1) (0,col) i j) := by
  intro I s α x e phase transfer hSum
  let ζ := (1 + (Q.history (k+1)).2)⁻¹
  have hAtom := packet9RouteB_singletonContact_hasSum col (Q.source (k+1)) i j p η
  refine ((hSum.mul_left ζ).add hAtom).congr_fun fun y => ?_
  have hPrep :
      Q.sourcePrepared (k+1) [e y] 2 (fun l => (α l,y.1 l)) (x y ∘ Sum.inl) =
      ζ * D.sourceR (k+1) (e y) (orderedField (Q.paired k) (Q.sourcePrepared k) [e y])
        2 (fun l => (α l,y.1 l)) (x y ∘ Sum.inl) +
      sourceLocal (e y) (Q.source (k+1) (e y)) 2 (fun l => (α l,y.1 l)) (x y ∘ Sum.inl) := by
    simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
      Item5PrimitivePrefix.sourcePrefix, ite_true, sourceRGRawAdd, sourceRGRawNormalize,
      Nat.reduceDiv, pow_one, ζ,
      Item5PrimitivePrefix.state, KernelChart.z, Fin.val_last]
    rw [ite_eq_left (show k + 1 ≠ 0 ∧ True from ⟨by omega, trivial⟩)]
  rw [hPrep]
  change (_ * _ + _) * phase y * transfer y =
    _ * (_ * phase y * transfer y) + _ * phase y * transfer y
  ring

/-- The physical symbol identifies the complete receiving singleton sum
on the field-pinned lattice. The scalar correction displays the prescribed
contact and the local value removed from the untrimmed carry. -/
theorem packet9RouteB_sourcePrepared_singleton_hasSum_of_f54Mass
    (A : AdaptedInfraredCutoffData) (Q : Item5PrimitivePrefix (physicalKernelChart A false))
    (k : ℕ) (col : Fin 3) (i j : Fin 2) (p : Fin 2 → ℝ × ℝ) (η : ℝ × ℝ)
    {κ : ℝ} (hκ : 0 < κ) :
    let e : CoefficientRgEdge := (0,col)
    let D := physicalNativeShellChart A
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    let H := bilinear e (orderedField (Q.paired k) (Q.sourcePrepared k) [e])
    let V := Q.sourcePrepared (k+1)
    let c := (1 + (Q.history (k+1)).2)⁻¹
    let s := nativeUVC3LatticeSlots 2 1 (by decide)
    PhysicalT2SourceCovariant D.shell.p V →
    (∀ a m x (π : Equiv.Perm (Fin 2)), H (a ∘ π) (m ∘ π) (x ∘ π) = (π.sign : ℂ) * H a m x) →
    sourceBilinearMass κ (infraredScale D.shell k) H < ⊤ →
    sourceBilinearMass κ (infraredScale D.shell (k+1)) (bilinear e (V [e])) < ⊤ →
    (∀ a, momentumNorm (p a) ≤ jetEnlargedSamplingRadius D (k+1)) →
    InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta D.shell.p α p l) + η) →
    HasSum (fun y : (Fin 2 → JetMultiIndex) × RGAnchoredPositionTuple 2 =>
      let x := y.2.val ∘ s.symm
      let e' : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr 0)), col)
      V [e'] 2 (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
        (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
        o4WardSamplingPhase η (rgIntegerDisplacement (x (.inr 0))))
      (c * sourceBilinearSymbol α (H α) p + (Q.source (k+1) e i j - c * Q.bilinearRead k e i j)) := by
  intro e D α H V c s hCov hAlt hIn hOut hp hRec
  obtain ⟨cap,hcap,hSymbol⟩ := Item5PrimitivePrefix.routeB_singleton_symbol_of_mass A
  have hScale (l : ℕ) : 0 < infraredScale D.shell l := div_pos D.shell.dStar.property (by positivity)
  have hIn' : sourceBilinearMass (min κ cap) (infraredScale D.shell k) H < ⊤ :=
    (receiving_sourceBilinearMass_mono (min_le_left ..) (hScale k) H).trans_lt hIn
  have hValue := hSymbol (min κ cap) (lt_min hκ hcap) (min_le_right ..)
    Q k e i j p hAlt hIn' hp
  have hMass : ∀ m : Fin 2 → JetMultiIndex, Summable (fun x => ‖bilinear e (V [e]) α m x‖) := by
    rw [sourceBilinearMass_eq_sum] at hOut
    have hSector : sectorMass κ (infraredScale D.shell (k+1)) (bilinear e (V [e]) α) < ⊤ :=
      (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ α)).trans_lt hOut
    exact sector_summable (hScale (k+1)) hκ.le _ hSector
  rw [← hValue]
  exact packet9RouteB_singletonAnchored_hasSum_symbol_of_abs V hCov col α p η hRec hMass

/-- The prepared and untrimmed singleton bilinears of the sign-corrected
reference prefix carry the exterior sign at every shell. -/
theorem packet9RouteBReference_singletonBilinears_alternating
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin) (k : ℕ) (e : CoefficientRgEdge) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c F hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let L := bilinear e (Q.sourcePrepared k [e])
    let H := bilinear e (orderedField (Q.paired k) (Q.sourcePrepared k) [e])
    (∀ a m x (π : Equiv.Perm (Fin 2)), L (a ∘ π) (m ∘ π) (x ∘ π) = (π.sign : ℂ) * L a m x) ∧
    (∀ a m x (π : Equiv.Perm (Fin 2)), H (a ∘ π) (m ∘ π) (x ∘ π) = (π.sign : ℂ) * H a m x) := by
  intro Z Q L H
  let X := (packet9RouteBReferenceAllOrderRun A b g (-c) F hfin).toPrimitive
  have hQ : Q = X := congrArg Item5PrescribedExpansion.toPrimitive
    (packet9RouteBReferenceAllOrderRun_negatedContacts A b g c F hfin)
  let D := physicalKernelChart A false
  have hLift (K : SourceBilinearKernel) (a : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2)) :
      liftBilinear e (sourceBilinearAlternating K) 2 (a ∘ π) (x ∘ π) =
        (π.sign : ℂ) * liftBilinear e (sourceBilinearAlternating K) 2 a x :=
    sourceBilinearAlternating_comp K (Prod.fst ∘ a) (Prod.snd ∘ a) (fun l => x l - anchor e) π
  have hContraction (j : ℕ) (a : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2))
      (h : X.sourcePrepared j [e] 2 (a ∘ π) (x ∘ π) =
        (π.sign : ℂ) * X.sourcePrepared j [e] 2 a x) :
      orderedField (X.paired j) (X.sourcePrepared j) [e] 2 (a ∘ π) (x ∘ π) =
        (π.sign : ℂ) * orderedField (X.paired j) (X.sourcePrepared j) [e] 2 a x := by
    simp only [orderedField, allocate, h, sourceRGRawColorContraction_comp,
      mul_left_comm (_ : ℂ) (π.sign : ℂ), ← Finset.mul_sum, tsum_mul_left, mul_add]
  have hPrep (j : ℕ) (a : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2)) :
      X.sourcePrepared j [e] 2 (a ∘ π) (x ∘ π) = (π.sign : ℂ) * X.sourcePrepared j [e] 2 a x := by
    induction j with
    | zero =>
      rw [X.sourcePrepared_zero_eq_endpoint rfl]
      exact ((packet9RouteBReferenceAllOrderRun_initial_law A b g (-c) F hfin) (e,[]) 2 a x).1 π
    | succ j _ =>
      let K := orderedField (X.paired j) (X.sourcePrepared j) [e]
      let z := (1 + (X.history (j+1)).2)⁻¹
      let l := X.source (j+1) e
      have hRem (u : Fin 2 → JetLeg) (y : Fin 2 → Pt) :
          D.sourceR (j+1) e K 2 u y =
            liftBilinear e (sourceBilinearAlternating (fun β =>
              @sourceBilinearSpatialRemainder D.sampler D.shell (j+1) (bilinear e K β))) 2 u y := by
        simp [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear, sourceRGRawSector, bilinear]
      have hSucc (u : Fin 2 → JetLeg) (y : Fin 2 → Pt) :
          X.sourcePrepared (j+1) [e] 2 u y =
            z * D.sourceR (j+1) e K 2 u y + sourceLocal e l 2 u y := by
        have hj : j+1 ≠ 0 := by omega
        simp only [Item5PrimitivePrefix.sourcePrepared, Item5PrimitivePrefix.sourcePrefix,
          KernelChart.sourceInput, Item5PrimitivePrefix.state, KernelChart.z, Fin.val_last,
          eq_self, and_true, ite_eq_left hj, ite_true, sourceRGRawAdd, sourceRGRawNormalize,
          Nat.reduceDiv, pow_one, D, K, z, l]
      rw [hSucc, hSucc, hRem, hRem, hLift]
      unfold sourceLocal
      rw [hLift]
      ring
  constructor
  · intro a m x π
    dsimp only [L]
    rw [hQ]
    exact hPrep k (fun l => (a l,m l)) (fun l => x l + anchor e) π
  · intro a m x π
    dsimp only [H]
    rw [hQ]
    exact hContraction k (fun l => (a l,m l)) (fun l => x l + anchor e) π
      (hPrep k (fun l => (a l,m l)) (fun l => x l + anchor e) π)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
