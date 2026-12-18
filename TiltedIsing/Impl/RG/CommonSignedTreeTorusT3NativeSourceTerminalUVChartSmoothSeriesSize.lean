-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRootedSeriesSize
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWord
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWordReadout

/-! # The full absolute smooth receiving series at a fixed source word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Matrix Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => (Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E)

/-- Sum the dimension-two weighted smooth receiving rows of the
physical shell-zero covariance over all orders and all labelled
allocations at a fixed nonempty source word. -/
theorem physicalT3_uvSourcedSmoothChartSeries_sizeMass_le_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M a κ ρ s L v σ : ℝ} (hη : 0 < η) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) (hL : 0 ≤ L) (hv : 0 < v)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix cut.cutoff.weights G.twist).det‖ ≠ 0)
    (Gline δ : ℝ≥0∞) :
    let α := κ * Real.sqrt s
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let mult (w : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p w)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) w q)
    let t := 2 * L * firstStepPlanarWeightedNorm α f * ρ * Real.sqrt s
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let U (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) :=
      {p : Fin (k+1) → TorusFirstTreesInput T J[T,E] // VacuumTorusAllocationIncident e owner p}
    let K := 4 * Real.exp 4
    let base (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp ((t*K) * ((physicalTorusOuterWords
        (fun _ : Fin 1 => p) 0).length : ℝ))) *
        ENNReal.ofReal ((if p.isRight then a else 1) * uvUnaryTorusPatchActivity Q hT cut.cutoff.weights G.twist η M chart p)
    let reserve (p : TorusFirstTreesInput T J[T,E]) :=
      Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport p).card + σ * vacuumTorusInputSize p)
    let line x y := ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T α C x y)
    Summable (fun x => firstIntegrationSpatialWeight α x * ‖f x‖) →
    (∀ w, firstStepTorusWeightedNorm Γ[T] α (torusFirstStepMovingPeriodicRow T G.twist (mult w)) ≤ L) →
    (∀ k owner, ∀ p : U k owner, ∀ h : UVNativeTupleHistory p.val, uvPrincipalAllocatedPatchPrice (E := E) C
      chart cut.cutoff.weights G.twist η M (h.assign (n := 1) (fun _ => 0))) →
    (∀ x, (∑' y, line x y) ≤ Gline) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (reserve p) * base p) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    4 * (Gline * δ / ENNReal.ofReal v) ≤ 1/4 →
    let src j := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val)).1.val.1
    let mass {k owner} (p : U k owner) (h : UVNativeTupleHistory p.val) :=
      let H := h.assign (n := 1) (fun _ => 0)
      let b := ((a^(m+1) : ℝ) : ℂ) * physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C e H owner
      let label := physicalT3OuterEmittingLabel H
      let η (i : Fin h.degree) (w : Fin 2) := if (label i).2 = 0 then jetWhiteLabel w else jetBlackLabel w
      let recv (i : Fin h.degree) := physicalT3AssignedSiteReadout G
        (physicalT3UVSmoothOutgoingVector G S O cut r o (label i))
      ∑ w : Fin h.degree → Fin 2, ∑ x : Fin h.degree → Q[T],
        (ρ * Real.sqrt s)^h.degree / s^2 *
          (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src x))) *
            ‖b * ∏ i, recv i (η i (w i)) (x i)‖)
    (∑' k : ℕ, ∑ owner : Fin (m+1) → Fin (k+1),
      ∑' i : Σ p : U k owner, UVNativeTupleHistory p.val, ENNReal.ofReal (Real.exp (σ * ∑ j, vacuumTorusInputSize (i.1.val j)) * mass i.1 i.2)) ≤
      (12 * δ) / ENNReal.ofReal (s^2) := by
  intro α f mult t C U K base reserve line hf hgrid hpatch hline hactivity hbranch src mass
  have hM₀ : 0 ≤ firstStepPlanarWeightedNorm α f :=
    tsum_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have ht : 0 ≤ t := by
    dsimp only [t]
    positivity
  let row {k owner} (p : U k owner) (h : UVNativeTupleHistory p.val) :=
    ((t^h.degree * (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T]
      (Sum.elim src (fun i => torusFirstStepModeQuotientEquiv T (h.emitter i).2.1))) +
        σ * ∑ j, vacuumTorusInputSize (p.val j)) *
      a^(m+1)) : ℝ) : ℂ) *
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C e (h.assign (n := 1) (fun _ => 0)) owner
  have hsum := physicalT3_uvSourcedChartRootedSeries_sizeMass_le_of_patchPrices Q hT cut G.twist C
    e chart (σ := σ) hη ha ha₁ ht hκ hs.le hdet Gline δ hv hpatch hline hactivity hbranch
  rw [div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum bot_le)
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro owner _
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  rintro ⟨p, h⟩
  let H := h.assign (n := 1) (fun _ => 0)
  let b₀ := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C e H owner
  let b := ((a^(m+1) : ℝ) : ℂ) * b₀
  let z i := torusFirstStepModeQuotientEquiv T (h.emitter i).2.1
  have hword := physicalT3_uvSmoothOutgoingWord_chartMass_le_of_gridRows G S O hO cut r hr o ho H
    src b hκ hρ hs hL hf hgrid
  let scale := Real.exp (σ * ∑ j, vacuumTorusInputSize (p.val j))
  have hscale : 0 ≤ scale := Real.exp_nonneg _
  have hm := ENNReal.ofReal_le_ofReal hword
  rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < s^2)] at hm
  have hweighted := mul_le_mul_of_nonneg_left hm (show 0 ≤ ENNReal.ofReal scale from bot_le)
  rw [← ENNReal.ofReal_mul hscale, ← mul_div_assoc, ← ENNReal.ofReal_mul hscale] at hweighted
  convert hweighted using 2
  · dsimp only [mass]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    let shift := Equiv.piCongrRight (fun i : Fin h.degree => Equiv.addRight (z i))
    exact (Equiv.sum_comp shift _).symm
  · change ENNReal.ofReal ‖row p h‖ * (ENNReal.ofReal (s^2))⁻¹ =
      ENNReal.ofReal (scale * (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T]
        (Sum.elim src z))) * ‖b‖ * t^h.degree)) / ENNReal.ofReal (s^2)
    rw [div_eq_mul_inv]
    congr 2
    simp only [row, b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht _),
      Real.norm_of_nonneg (pow_nonneg ha.le _), Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_add]
    dsimp only [scale, z, b₀, H]
    ring

end TiltedIsing.Impl.RG.Packet3
