-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeAllocatedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusLiftReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusRooted
import Mathlib.Tactic

/-! # Use the same selected native charts on the regular long torus rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Matrix Transfer
open scoped ENNReal Classical

private theorem vacuumTorusInputSize_of_project
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (q : TorusFirstTreesInput T J) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hq : q.map id Subtype.val = P.project T hi) :
    (P.edges.card : ℝ) = vacuumTorusInputSize q := by
  rcases P with P | e <;> rcases q with Q | f
  · have hi' : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (rgPlanarPatternSupportFinset P : Set HexVertex) :=
      hi
    have he : Q = torusFirstTrees_projectPlanarPattern T P hi' := Sum.inl.inj hq
    rw [vacuumTorusInputSize, he, torusFirstStep_projectPlanarPattern_size]
    simp [TorusFirstTreesPlanarInput.edges, rgPlanarPatternEdges_card]
  · cases hq
  · cases hq
  · simp [TorusFirstTreesPlanarInput.edges, vacuumTorusInputSize]

/-- The selected native charts can be used on the actual long-torus
rows without requiring the entropy selection to depend on the
regular lift. The lift supplies the spatial payment and the native
patch supplies the pressure payment on its own contraction. -/
theorem physicalVacuumTreeSplit_longTorus_allocated_mass_of_nativeRootCaps
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d₀ : ℝ) (hd : 0 < d₀)
    (hangle : d₀ ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d₀)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d₀ + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d₀ hd hangle)
    (hsep : 6*d₀ < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (j : Fin 2)
    (chart : ∀ x : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)),
      Bool → TorusFirstTreesInputChart (torusFirstTreesInputPattern x))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {M a : ℝ} (hM₀ : 0 ≤ M) (ha : 0 < a) (ha₁ : a ≤ 1) {σ c s H : ℝ}
    (hc : 0 ≤ c) (hcσ : 2*c ≤ σ) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hH : D.shapeConstant ≤ H)
    {v : ℝ} (hv : 0 < v) (Pline dmass : ℝ≥0∞) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let α := c * Real.sqrt s
    let line x y := ENNReal.ofReal (4*Real.exp 4) * (2*vacuumTorusSelectedSupportLine T α C x y)
    let det x tag := ‖((chart x tag).patchMatrix weight G.twist).det‖
    let cost x tag := Real.exp (η * ((chart x tag).n : ℝ)) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (chart x tag).selected.Residual)
    let coeff x tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag x
    let charge x := if x.isRight then a else 1
    let activity x := ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
      ∑ tag, ENNReal.ofReal (charge x * coeff x tag / det x tag * cost x tag)
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    (∀ x tag, coeff x tag ≠ 0 → det x tag ≠ 0) →
    (∀ x, (∑' y, line x y) ≤ Pline) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ dmass) →
    4 * (Pline * dmass / ENNReal.ofReal v) ≤ 1/4 →
    let A := VacuumRegularTorusAllocatedTuple D T e owner
    let I₀ := Σ p : A, VacuumTorusTupleHistory p.val
    let hist (i : I₀) : VacuumRegularAllocatedHistory D T (k := k+1) e := ⟨owner,i.1,i.2⟩
    let I := {i : I₀ // vacuumTreeSystole T / 4 ≤ (hist i).treeLength hT ((hist i).shortestLift hT)}
    let row (i : I) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r e
      (.longTorus j (hist i.val) i.property)
    let decay := Real.exp (-c * (Real.sqrt (1 / (24*H)) * Real.sqrt ((T.scale : ℝ)*s)))
    (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal (decay / a^(m+1)) *
      (dmass * (1/4)^k / ((m+1).factorial : ℝ≥0∞)) := by
  intro C α line det cost coeff charge activity symbol χs hSpec hmass hdet hline hroot hbranch A I₀ hist I row decay
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let U := {p : Fin (k+1) → TorusFirstTreesInput T J // VacuumTorusAllocationIncident e owner p}
  let F (p : U) := VacuumTorusTupleHistory p.val
  let K := Σ p : U, F p
  let embed (i : I₀) : K := ⟨⟨i.1.val,i.1.2.2⟩,i.2⟩
  have hembed : Function.Injective embed := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    obtain ⟨h₁,h₂⟩ := Sigma.mk.inj_iff.mp h
    have hp : p = q := Subtype.ext (congrArg (fun x : U => x.val) h₁)
    subst q
    obtain rfl := eq_of_heq h₂
    rfl
  let w (p : Fin (k+1) → TorusFirstTreesInput T J) :=
    let words := physicalTorusOuterWords p
    let label := firstTreeInputSlotLabel words
    let q t := rgBerezinCoordinateIndex T (label t).1
    let d t v := torusFirstStepModeCoordinates (q t).out - torusFirstStepModeCoordinates (q v).out
    let wt t v := firstIntegrationSpatialWeight α (d t v +
      (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (d t v)).val)
    vacuumCoordinateLineWeight (firstTreeInputWordFamily words) (fun l => (label l).2 != 0) wt
  let size (p : U) := ∏ v, Real.exp (σ * vacuumTorusInputSize (p.val v))
  let f (p : U) (h : F p) :=
    (((size p * w p.val h : ℝ)) : ℂ) * (((a^(m+1) : ℝ)) : ℂ) *
      physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e ⟨p.val,h⟩ owner
  have hsizes (p : U) : 0 ≤ size p := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hw (p : U) (i : F p) : 0 ≤ w p.val i := by
    unfold w vacuumCoordinateLineWeight
    exact Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hsym (x y : QuotientHexVertex (rgPeriodLattice T.basis)) : line x y = line y x := by
    dsimp only [line, vacuumTorusSelectedSupportLine]
    rw [add_comm]
  have hcap := vacuumTreeSplit_torusAllocated_mass_le_of_tupleBounds T e owner activity line hsym hv
    Pline dmass hline hroot hbranch F f (by
      intro p
      have h := physicalVacuumNativeTorus_allocatedTupleMass_of_stencilMass Q hT G cut S O
        weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr e owner p.val p.property j α
        (fun w => chart (p.val w)) hy₀ hy₁ hy₂ hη hA₀ hA₀η hM₀ ha ha₁ σ
        hSpec hmass (fun w tag => hdet (p.val w) tag)
      refine (le_of_eq (tsum_congr fun i => ?_)).trans h
      change ENNReal.ofReal ‖((size p * w p.val i : ℝ) : ℂ) * ((a^(m+1) : ℝ) : ℂ) *
        physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e ⟨p.val,i⟩ owner‖ = _
      rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hsizes p) (hw p i))])
  let Hmass (i : I₀) :=
    (∏ v, Real.exp (2*c * ((vacuumRegularLiftReference D T hT e owner i.1).endpoint v).edges.card)) *
      w i.1.val i.2 * ‖physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j (hist i)‖
  have hlong := physicalVacuumTreeSplit_longTorus_allocated_mass_le_weightedRows
    D β ξ hT G cut S O r e owner j hs hs₁ hH hc
  change (∑' i : I, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal decay * ∑' i : I₀, ENNReal.ofReal (Hmass i) at hlong
  refine hlong.trans ?_
  have hf (i : I₀) : ENNReal.ofReal (Hmass i) ≤
      ENNReal.ofReal ((a^(m+1))⁻¹) * ENNReal.ofReal ‖f (embed i).1 (embed i).2‖ := by
    have ha' := pow_pos ha (m+1)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha'.le)]
    apply ENNReal.ofReal_le_ofReal
    simp only [f,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (hsizes _) (hw _ _)),
      Real.norm_of_nonneg ha'.le]
    have he : (a^(m+1))⁻¹ * (size (embed i).1 * w (embed i).1.val (embed i).2 * a^(m+1) *
        ‖physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e ⟨(embed i).1.val,(embed i).2⟩ owner‖) =
        (size (embed i).1 * w i.1.val i.2) *
          ‖physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j (hist i)‖ := by
      let R := ‖physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j (hist i)‖
      change (a^(m+1))⁻¹ * (size (embed i).1 * w i.1.val i.2 * a^(m+1) * R) =
        (size (embed i).1 * w i.1.val i.2) * R
      field_simp [ha.ne']
    rw [he]
    unfold Hmass
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (hw (embed i).1 (embed i).2)
    apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) fun v _ => ?_
    let R := vacuumRegularLiftReference D T hT e owner i.1
    rw [vacuumTorusInputSize_of_project (i.1.val v) (R.endpoint v) (R.embedded v) (R.projects v)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcσ
      (by cases i.1.val v <;> simp [vacuumTorusInputSize]))
  refine (mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum hf) bot_le).trans ?_
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((ENNReal.tsum_comp_le_tsum_of_injective hembed (fun i : K => ENNReal.ofReal ‖f i.1 i.2‖)).trans hcap) bot_le

end TiltedIsing.Impl.RG.Packet3

