-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortPlanarSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortPlaneInverse
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortPlanarStencil
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedPlaneDegree
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal InnerProductSpace

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Sum the physical short comparison over the original signed planar
transport on the member's actual weighted line and patch caps. -/
theorem physicalT3_uvSmoothAlternating_shortSum_of_reservedStencil
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O 0 p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O 0 p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0 i k))
    (hr : r ≠ 0) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hdCut : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d hdCut hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (Lpatch : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O 0 (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ a : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ) (ha : 0 < a) (ha₁ : a ≤ 1)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    {κ ρ s Rgrid v L δ B : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hR : 0 ≤ Rgrid) (hV : 0 < v)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (A : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞) :
    let Γ := torusFirstStepModePeriodLattice T
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let I := {i : PhysicalT3UVChartFibre T w // VacuumRegularInputs D i.2.2.1.val}
    let hist (i : I) := physicalT3_uvSmoothChartRegularHistory D w i.val i.property
    let J := Σ i : I, (hist i).Lifts hT
    let K := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let R := {k : K // VacuumPlanarTupleRegular D k.2.2.1}
    let positive (j : J) := 2 ≤ j.1.val.2.2.2.degree
    let pick (i : I) := (hist i).shortestLift hT
    let isShort (j : J) := (hist j.1).treeLength hT j.2 < vacuumTreeSystole T / 4
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let torus (i : I) := alt (physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i.val)
    let planar (k : R) := alt (physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O
      (Subtype.val ∘ w) k.val.2.1 k.val.2.2.1 k.val.2.2.2.val
        (Nat.sub_add_cancel k.val.2.2.2.property) src κ ρ s hρ hs)
    let f (x : HexCoord) := firstIntegrationSpatialWeight μ x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable f → (∑' x, f x) ≤ M →
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ (κ * Real.sqrt s)
      (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ Rgrid) →
    (∀ k (owner : Fin (m+1) → Fin (k+1)) (p : VacuumRegularTorusAllocatedTuple D T w owner),
      let ref := vacuumRegularLiftReference D T hT w owner p
      let patch v tag := vacuumPlanarInputPatch Lpatch Pmatch tag (ref.endpoint v)
      let det v tag := ‖(rgTorusPatchMatrix
        (vacuumFirstChange_projectPatch T Lpatch Pmatch tag (ref.endpoint v) (ref.embedded v))
        (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
      let coeff v tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag (p.val v)
      let aCharge v := if (p.val v).isRight then a else 1
      (∀ v tag, coeff v tag ≠ 0 → det v tag ≠ 0) ∧
      (∀ v, (∑ tag, ENNReal.ofReal (aCharge v * coeff v tag / det v tag *
        (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual) *
        Real.exp (5*η*((patch v tag).1 : ℝ)))) ≤ A (p.val v))) →
    let α := κ * Real.sqrt s
    let price := 4 * Real.exp 4
    let t := 2 * Rgrid * ρ * Real.sqrt s
    let scale := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (η⁻¹ + 2*(M*price)/η^2)
    let Z := ENNReal.ofReal (scale / s^2)
    let Fsrc := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (fun e : E => torusFirstStepModeQuotientEquiv T
        (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1)))
    let charge := a^(m+1) / Fsrc
    t * price + 2 * α ≤ η →
    Summable (fun x => firstIntegrationSpatialWeight α x * f x) →
    (∑' x, firstIntegrationSpatialWeight α x * f x) ≤ L →
    (∀ x, (∑' q, if x ∈ torusFirstTreesInputSupport q then
      A q * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport q)
      else 0) ≤ ENNReal.ofReal δ) →
    4 * (ENNReal.ofReal (8 * price * L) * ENNReal.ofReal δ / ENNReal.ofReal v) ≤ 1/4 →
    12 * ENNReal.ofReal δ * Z ≤ ENNReal.ofReal (charge * B) →
    let history _ owner u :=
      (physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT w owner u).choose_spec.choose
    let data := physicalT3_uvSmoothChartRegularPlaneOrders_equiv_with_inverse D hT w history
    ∀ hd : ∀ x, x.1.val.2.2.2.degree = (data.choose x).2.2.2.degree,
    let F := physicalT3_uvRegularPositiveLift_equiv_of_degree D hT w data.choose hd
    let Short := {i : I // isShort ⟨i,pick i⟩ ∧ 2 ≤ i.val.2.2.2.degree}
    let diff (i : Short) := ‖torus i.val - planar (F ⟨⟨i.val,pick i.val⟩,i.property.2⟩)‖
    Summable diff ∧ (∑' i, diff i) ≤ B := by
  intro Γ src I hist J K R positive pick isShort alt torus planar f symbol χs hSpec hRest
    hf hMass g hReceive hPatch α price t scale Z Fsrc charge hReserve hLine hLineMass hRoot hBranch
    hBudget history data hd F Short diff
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hPrice : 1 ≤ price := by
    dsimp only [price]
    linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4)]
  have hf₀ i : 0 ≤ f i := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hCharge : 0 < charge := div_pos (pow_pos ha _) (Real.exp_pos _)
  refine physicalT3_uvSmoothAlternating_shortSum_of_slotReserve D β ξ hT G S O cut r o w hκ hρ hs ht
    hPrice hV (reserve := η) (by simpa only [mul_assoc] using hReserve) f hf₀ A _ Z hCharge hB hBudget hLine hLineMass hRoot hBranch F ?_
  let C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ :=
    fun i j => (vacuumShortQuotientLine T f (rgBerezinCoordinateIndex T i)
      (rgBerezinCoordinateIndex T j) : ℂ)
  let activity (q : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))) :=
    ENNReal.ofReal (Real.exp (-η * ((physicalTorusOuterWords (fun _ : Fin 1 => q) 0).length : ℝ))) * A q
  let bound (i : I) :=
    let q := i.val.2.2.1.val
    let h := i.val.2.2.2
    (ENNReal.ofReal (t^h.degree) *
      (h.selectedMass α C * (ENNReal.ofReal (price^(h.degree + i.val.1)) *
        ∏ v, ENNReal.ofReal (Real.exp (2*α*(torusFirstTreesInputSupport (q v)).card)) *
          activity (q v)))) /
      ((i.val.1+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) * Z
  intro q
  let x : Subtype positive := ⟨⟨q.val,pick q.val⟩,q.property.2⟩
  let y := F x
  let compare (x : J) (y : R) := ENNReal.ofReal (charge * ‖torus x.1 - planar y‖) ≤ bound x.1
  change compare x.val y
  have hX : (F.symm y).val = x.val := congrArg Subtype.val (F.symm_apply_apply x)
  clear_value y
  rcases y with ⟨⟨k,owner,u,g₀⟩,hu⟩
  let U := (⟨u,hu⟩ : {u : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D u})
  let y₀ : R := ⟨⟨k,owner,u,g₀⟩,hu⟩
  let p₀ := vacuumRegularPlanarTupleProject D T hT w owner U
  let Histo := history k owner U
  let h := Histo.symm g₀.val
  let a₀ : PhysicalFieldRegularAllocatedHistory D T w k 1 := ⟨owner,p₀,(h.assign (n := 1) (fun _ => 0)).2⟩
  let j : J := ⟨⟨⟨k,owner,⟨p₀.val,p₀.property.2⟩,h⟩,p₀.property.1⟩, (a₀.planarLiftEquiv hT).symm ⟨U,rfl⟩⟩
  have hPair : x.val = j := hX.symm.trans
    (physicalT3_uvRegularPositiveLift_symm_of_signedSlots D hT w owner U g₀ hd)
  have hShortest : j.2 = pick j.1 :=
    (congrArg (fun j : J => j.2 = pick j.1) hPair) ▸ rfl
  have hShort : isShort j := (congrArg isShort hPair) ▸ q.property.1
  have hShort' : a₀.treeLength hT (a₀.shortestLift hT) < vacuumTreeSystole T / 4 := by
    change a₀.treeLength hT j.2 < _ at hShort
    rwa [hShortest] at hShort
  let n := g₀.val.degree - 2
  have hn₀ : n+2 = g₀.val.degree := Nat.sub_add_cancel g₀.property
  have hn : n+2 = h.degree := hn₀.trans
    (physicalFieldRegularPlaneFastHistory_symm_degree_of_signedSlots D hT w owner U g₀.val).symm
  have hg₀ : Histo h = g₀.val := Histo.apply_symm_apply _
  have hp : n+2 = (Histo h).degree := hn₀.trans (congrArg UVPlaneFastTupleHistory.degree hg₀).symm
  obtain ⟨hDet,hAct⟩ := hPatch k owner p₀
  have hPoint := physicalT3_uvSmoothChartRow_short_le_of_reservedStencil D β hβ ξ hξ hT G cut
    hy₀ hy₁ hy₂ S O r himage hr o ho hslow Q weight d hdCut hangle hchart hscale hO hinside hcut hsep
    Lpatch Pmatch hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ ha ha₁ w owner U
    hκ hρ hs hR A hSpec hRest hf hMass hReceive hDet hAct h hn hp hShortest hShort'
  have hRead (g₁ : UVPlaneFastTupleHistory u.val.1) (hg : g₁ = g₀.val) (hp : n+2 = g₁.degree) :
      alt (physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O (Subtype.val ∘ w)
        owner u g₁ hp src κ ρ s hρ hs) = planar y₀ := by
    subst g₁
    rfl
  simp only [mul_assoc (2 : ℝ) κ (Real.sqrt s)] at hPoint
  rw [hPair]
  refine (le_of_eq ?_).trans hPoint
  exact congrArg (fun p => ENNReal.ofReal (charge * ‖torus j.1 - p‖))
    (hRead (Histo h) hg₀ hp).symm

end TiltedIsing.Impl.RG.Packet3
