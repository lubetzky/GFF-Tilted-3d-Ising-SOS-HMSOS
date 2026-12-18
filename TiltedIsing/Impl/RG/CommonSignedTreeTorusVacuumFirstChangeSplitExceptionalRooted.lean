-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeAllocatedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusRooted
import Mathlib.Tactic

/-! # Root the exceptional, native cutoff rows at the first source -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Matrix Transfer
open scoped ENNReal Classical

/-- At each absorbed cutoff, the native first-exceptional rows admit
a rooted order bound with the original two factorials and the size
penalty paid at the unique marked endpoint. -/
theorem physicalVacuumExceptionalCutoff_allocated_mass_of_stencil_and_rootCaps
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
    {M a : ℝ} (hM₀ : 0 ≤ M) (ha : 0 < a) (ha₁ : a ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ)
    {v : ℝ} (hv : 0 < v) (Pline dmass : ℝ≥0∞) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let line x y := ENNReal.ofReal (4*Real.exp 4) * (2*vacuumTorusSelectedSupportLine T 0 C x y)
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
    let I := PhysicalVacuumExceptionalCutoffIndex D T e owner
    let row (i : I) := physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r e owner j i
    let g := min D.cstar (18*D.shapeConstant)⁻¹
    let decay := Real.exp (-σ*g*(T.scale : ℝ))
    (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal (decay / a^(m+1)) *
      (dmass * (1/4)^k / ((m+1).factorial : ℝ≥0∞)) := by
  intro C line det cost coeff charge activity symbol χs hSpec hmass hdet hline hroot hbranch I row g decay
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let U := {p : Fin (k+1) → TorusFirstTreesInput T J // VacuumTorusAllocationIncident e owner p}
  let F (p : U) := VacuumTorusTupleHistory p.val
  let H := Σ p : U, F p
  let embed (i : I) : H := ⟨⟨i.1.val.1,i.1.property⟩,i.1.val.2⟩
  have hembed : Function.Injective embed := by
    rintro ⟨⟨⟨p,i⟩,hp⟩,step⟩ ⟨⟨⟨q,jhist⟩,hq⟩,step'⟩ heq
    have huv : (⟨⟨p,hp⟩,i⟩ : H) = ⟨⟨q,hq⟩,jhist⟩ := heq
    obtain ⟨he,hh⟩ := Sigma.mk.inj_iff.mp huv
    have hpq : p = q := congrArg Subtype.val he
    subst q
    obtain rfl := eq_of_heq hh
    have hn : ¬ VacuumRegularInputs D p := by
      intro hreg
      obtain ⟨P,hP,hsize⟩ := step.property.1
      exact (not_lt_of_ge hsize) (hreg step.val P hP)
    let unique : Subsingleton (VacuumFirstExceptionalEndpoint D p) :=
      (vacuumFirstExceptionalEndpoint_nonempty_unique D p hn).2
    rw [Subsingleton.elim step step']
  let size (p : U) := ∏ v, Real.exp (σ * vacuumTorusInputSize (p.val v))
  let f (p : U) (h : F p) :=
    ((size p : ℝ) : ℂ) * (((a^(m+1) : ℝ)) : ℂ) *
      physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e ⟨p.val,h⟩ owner
  have hsym (x y : QuotientHexVertex (rgPeriodLattice T.basis)) : line x y = line y x := by
    dsimp only [line, vacuumTorusSelectedSupportLine]
    rw [add_comm]
  have hcap := vacuumTreeSplit_torusAllocated_mass_le_of_tupleBounds T e owner activity line hsym hv
    Pline dmass hline hroot hbranch F f (by
      intro p
      have h := physicalVacuumNativeTorus_allocatedTupleMass_of_stencilMass Q hT G cut S O
        weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr e owner p.val p.property j 0
        (fun w => chart (p.val w)) hy₀ hy₁ hy₂ hη hA₀ hA₀η hM₀ ha ha₁ σ
        hSpec hmass (fun w tag => hdet (p.val w) tag)
      refine (le_of_eq (tsum_congr fun z => ?_)).trans (h.trans (le_of_eq ?_))
      · change ENNReal.ofReal ‖(size p : ℂ) * (((a^(m+1) : ℝ)) : ℂ) *
            physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e ⟨p.val,z⟩ owner‖ = _
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)]
        simp [C, vacuumCoordinateLineWeight, firstIntegrationSpatialWeight]
      · rfl)
  calc
    _ ≤ ∑' i : I, ENNReal.ofReal (decay / a^(m+1)) *
        ENNReal.ofReal ‖f (embed i).1 (embed i).2‖ := by
      apply ENNReal.tsum_le_tsum
      intro i
      have hh := physicalVacuumExceptionalCutoffRow_mass_le_reserved D β ξ hT G cut S O r e owner j i hσ
      refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ decay / a^(m+1))]
      congr 1
      change decay * ((∏ v, Real.exp (σ*vacuumTorusInputSize (i.1.val.1 v))) *
          ‖physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e i.1.val owner‖) = _
      have hs : 0 ≤ size (embed i).1 := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
      have ha' := pow_pos ha (m+1)
      simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg ha'.le]
      change decay * (size (embed i).1 * _) = _
      field_simp [ha.ne']
      <;> ring
    _ ≤ ∑' i : H, ENNReal.ofReal (decay / a^(m+1)) * ENNReal.ofReal ‖f i.1 i.2‖ :=
      ENNReal.tsum_comp_le_tsum_of_injective hembed
        (fun i : H => ENNReal.ofReal (decay / a^(m+1)) * ENNReal.ofReal ‖f i.1 i.2‖)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hcap bot_le

end TiltedIsing.Impl.RG.Packet3

