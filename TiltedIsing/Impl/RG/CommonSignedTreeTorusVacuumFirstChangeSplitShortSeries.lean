-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortRooted
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongSeries
import Mathlib.Tactic

/-! # Joint absolute mass of the actual regular short rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical ENNReal InnerProductSpace

/-- The matched short rows retain their labelled source allocation and
first changed entry. A single marked image supplies the winding rate
after the rooted sum over all connected orders. -/
theorem physicalVacuumTreeSplit_short_jointMass_of_stencil_and_rootCaps
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {hβ : β ∈ D.betaRange} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)

    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ a v : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hv : 0 < v) (Pline : ℝ≥0∞) {dmass s H : ℝ} (hdmass : 0 ≤ dmass)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hH : D.shapeConstant ≤ H) :
    let U (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) := VacuumRegularTorusAllocatedTuple D T e owner
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let mass (x : HexCoord) := firstIntegrationSpatialWeight μ x * ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    let price := 4*Real.exp 4
    let line x y := ENNReal.ofReal price * (2*vacuumShortSupportLine T mass x y)
    let patch {k : ℕ} {owner : Fin (m+1) → Fin (k+1)} (p : U k owner) v tag := vacuumPlanarInputPatch L Pmatch tag ((vacuumRegularLiftReference D T hT e owner p).endpoint v)
    let det {k : ℕ} {owner : Fin (m+1) → Fin (k+1)} (p : U k owner) v tag :=
      let R := vacuumRegularLiftReference D T hT e owner p
      ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch tag (R.endpoint v) (R.embedded v))
        (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let coeff {k : ℕ} {owner : Fin (m+1) → Fin (k+1)} (p : U k owner) v tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag (p.val v)
    let cost {k : ℕ} {owner : Fin (m+1) → Fin (k+1)} (p : U k owner) v tag := Real.exp (3*η*((patch p v tag).1 : ℝ)) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch p v tag).2.2.Residual)
    let charge {k : ℕ} {owner : Fin (m+1) → Fin (k+1)} (p : U k owner) v := if (p.val v).isRight then a else 1
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    (∀ (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (x z : HexCoord),
      (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (z : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      HasSum (physicalVacuumNativeSiteImage S O j x z) (C i k)) →
    (∀ k owner (p : U k owner) v tag, coeff p v tag ≠ 0 → det p v tag ≠ 0) →
    ∀ activity : TorusFirstTreesInput T J → ℝ≥0∞,
    (∀ k owner (p : U k owner) v, (∑ tag, ENNReal.ofReal (charge p v * coeff p v tag / det p v tag * cost p v tag)) ≤
      activity (p.val v)) →
    (∀ x, (∑' y, line x y) ≤ Pline) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ ENNReal.ofReal dmass) →
    4 * (Pline * ENNReal.ofReal dmass / ENNReal.ofReal v) ≤ 1/4 →
    let I (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) := PhysicalVacuumRegularShortIndex D hT e owner
    let row (i : Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)), I k owner) :=
      let z := i.2.2
      physicalVacuumTreeSplitRow D β ξ hT G cut S O r e
        (.short j ⟨i.2.1,z.1,z.2.1.val⟩ z.2.1.property z.2.2)
    let decay := Real.exp (-μ * Real.sqrt (1 / (8*H)) * Real.sqrt ((T.scale : ℝ)*s))
    Summable (fun i => ‖row i‖) ∧
      (∑' i, ‖row i‖) ≤ 2 * (dmass * (η⁻¹+2*(M*price)/η^2)) * (2/a)^(m+1) * decay := by
  intro U J C mass symbol χs price line patch det coeff cost charge hSpec hrest hf hM hImg hdet
    activity hdom hline hActivity hbranch I row decay
  let K₀ := η⁻¹+2*(M*price)/η^2
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀,price]; positivity
  have hgeom : Real.sqrt (1 / (8*H)) * Real.sqrt ((T.scale : ℝ)*s) ≤
      Real.sqrt (3 * vacuumTreeSystole T / 4) := by
    have hH₀ := D.shapeConstant_pos.trans_le hH
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 / (8 * H))]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (T.scale : ℝ) / (8*H) := by
        have h := mul_le_mul_of_nonneg_left hs₁ (show (0 : ℝ) ≤ T.scale by positivity)
        simpa only [mul_one, div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc]
          using mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (8*H)⁻¹ by positivity)
      _ = 3 * ((T.scale : ℝ) / (24 * H)) := by ring
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (vacuumTreeSystole_quarter_ge D hT hH) (by norm_num)
  have hdec : Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) ≤ decay := by
    unfold decay
    apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonpos_left hgeom (neg_nonpos.mpr hμ.le)
  have hfac {k : ℕ} (o : Fin (m+1) → Fin (k+1)) :
      (1 : ℝ) / ((m+1).factorial : ℝ) ≤ sourceAllocationFactor o := by
    unfold sourceAllocationFactor
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hp : 1 ≤ ∏ l, (Fintype.card {e // o e = l}).factorial :=
      Finset.one_le_prod (fun _ _ => Nat.factorial_pos _)
    exact_mod_cast hp
  have hrate (k : ℕ) (o : Fin (m+1) → Fin (k+1)) :
      (∑' z : I k o, ENNReal.ofReal ‖row ⟨k,o,z⟩‖) ≤
        ENNReal.ofReal ((dmass*K₀*decay) * (a⁻¹)^(m+1) * (1/4)^k * sourceAllocationFactor o) := by
    have h := physicalVacuumTreeSplit_short_allocated_mass_of_stencil_and_rootCaps D β ξ Q hT G cut S O
      weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j o L Pmatch hy₀ hy₁ hy₂
      hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ ha ha₁ hv Pline (ENNReal.ofReal dmass)
      hSpec hrest hf hM hImg (hdet k o) activity (hdom k o) hline hActivity hbranch
    refine h.trans ?_
    have hbranch' : (1/4 : ℝ≥0∞)^k = ENNReal.ofReal ((1/4 : ℝ)^k) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/4),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      simp
    rw [hbranch', ← ENNReal.ofReal_mul hdmass, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (m+1).factorial),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (dmass*K₀ * Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        a⁻¹^(m+1) * (1/4)^k) * (1 / ((m+1).factorial : ℝ)) := by
        unfold K₀
        rw [inv_pow]
        ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdec (mul_nonneg hdmass hK₀)) (by positivity)) (by positivity))
        (hfac o) (by positivity) (by positivity)
  have h := vacuumSigmaAllocatedOrders_norm_le I row
    (mul_nonneg (mul_nonneg hdmass hK₀) (Real.exp_nonneg _)) (inv_nonneg.mpr ha.le) hrate
  exact ⟨h.1,h.2.trans_eq (by unfold K₀; rw [div_eq_mul_inv]; ring)⟩

end TiltedIsing.Impl.RG.Packet3

