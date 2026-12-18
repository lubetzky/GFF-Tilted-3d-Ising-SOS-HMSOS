-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVJointDefect
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCutoffIndex
import Mathlib.Tactic

/-! # Restrict the established cutoff masses to the native UV scalar -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical FirstSourceGaussianBanach NNReal

private theorem branchMass_of_cutoffEmbedding {I J : ℕ → Type*} (f : (Σ k, J k) → ℝ)
    (hf₀ : ∀ z, 0 ≤ f z) {B : ℝ} (hf : Summable f ∧ (∑' z, f z) ≤ B)
    (g : ∀ k, I k → J k) (hg : ∀ k, Function.Injective (g k)) :
    Summable (fun z : Σ k, I k => f ⟨z.1,g z.1 z.2⟩) ∧
      (∑' z : Σ k, I k, f ⟨z.1,g z.1 z.2⟩) ≤ B := by
  let G (z : Σ k, I k) : Σ k, J k := ⟨z.1,g z.1 z.2⟩
  have hinj : Function.Injective G := by
    rintro ⟨k,a⟩ ⟨l,b⟩ h
    obtain rfl : k = l := congrArg Sigma.fst h
    exact congrArg (Sigma.mk k) (hg k (eq_of_heq (Sigma.mk.inj h).2))
  exact ⟨hf.1.comp_injective hinj, (tsum_comp_le_tsum_of_inj hf.1 hf₀ hinj).trans hf.2⟩

/-- The cutoff-zero short, long torus, long plane and exceptional rows
embed into the existing two-cutoff absolute majorant. The omitted row
uses its own single-cutoff bound, since its two-cutoff representation
contains a difference. -/
theorem physicalT3_nativeUV_cutoffDefect_le_of_cutoffMass
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (hj : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0)
    (fast : ℝ × ℝ → ℂ)
    (hC : physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0 =
      torusFirstTreesMovingSiteCovariance T G.twist fast)
    {R₀ : ℝ≥0} (hR : 0 < R₀) (B₀ : ℝ) :
    let j : Fin 2 := 0
    let A k := VacuumRegularAllocatedHistory D T (k := k+1) e
    (∀ k (a : A k) (u : a.Lifts hT), a.treeLength hT u < vacuumTreeSystole T / 4 → u.val.2 = 0) →
    let shortPred k (a : A k) := a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4
    let shortI k := Σ a : A k, {_u : Unit // shortPred k a} × a.Change
    let torusI k := Σ a : A k, {_u : Unit // ¬ shortPred k a}
    let planeI k := Σ a : A k, {u : a.Lifts hT // ¬ a.treeLength hT u < vacuumTreeSystole T / 4}
    let I k := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0
    let H k := Σ i : I k, Σ _ : {o : Fin (m+1) → Fin (k+1) //
      VacuumTorusAllocationIncident e o i.1 ∧ ¬ VacuumRegularInputs D i.1},
      VacuumFirstExceptionalEndpoint D i.1 × Unit
    let K k := VacuumPositiveOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k
    let omitRow (z : Σ k, K k) :=
      -physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        z.2.1 z.2.2.1 z.2.2.2.1 j
    (∀ l : Fin 2, Summable (fun v : Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        v.2.1 v.2.2.1 v.2.2.2 l‖)) →
    let ord (X : CoefficientRgFiniteSource E) :=
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j
    let aug X := grassmannScalarPart G.modes
      (physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r G.sites E X)
    let t := coefficientRgSourceTaylorReadout (fun X => Complex.log (aug X / aug 0)) e
    let F := Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k
    let original : Set F := {z | z.2.2.1.val.2 = 0}
    let row (z : F) := physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
      z.2.1 z.2.2.1 z.2.2.2 j
    let main := ∑' z : original, row z.val
    (∀ X, ‖X‖ ≤ (R₀ : ℝ) →
      Summable (fun k => ‖ord X k‖) ∧ (∑' k, ‖ord X k‖) ≤ B₀) →
    let joint (z : Σ k, PhysicalVacuumTreeSplitCutoffIndex D hT e k) :=
      physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r e z.2
    ∀ Bcut Bomit : ℝ,
    (Summable (fun z => ‖joint z‖) ∧ (∑' z, ‖joint z‖) ≤ Bcut) →
    (Summable (fun z => ‖omitRow z‖) ∧ (∑' z, ‖omitRow z‖) ≤ Bomit) →
    ‖t - main‖ ≤ 4 * Bcut + Bomit := by
  intro j A hshortImage shortPred shortI torusI planeI I H K omitRow hbare ord aug t F original row main hMass
    joint Bcut Bomit hJoint ho
  let short (k : ℕ) (z : shortI k) : PhysicalVacuumTreeSplitCutoffIndex D hT e k :=
    .inl ⟨.short 0 z.1 z.2.1.property z.2.2, trivial⟩
  let native (k : ℕ) (z : torusI k) : PhysicalVacuumTreeSplitCutoffIndex D hT e k :=
    .inl ⟨.longTorus 0 z.1 (le_of_not_gt z.2.property), trivial⟩
  let plane (k : ℕ) (z : planeI k) : PhysicalVacuumTreeSplitCutoffIndex D hT e k :=
    .inl ⟨.longPlane 0 z.1 z.2.val (le_of_not_gt z.2.property), trivial⟩
  let exc (k : ℕ) (z : H k) : PhysicalVacuumTreeSplitCutoffIndex D hT e k :=
    .inr ⟨z.2.1.val, ⟨⟨z.1, z.2.1.property.1⟩, z.2.2.1⟩, 0⟩
  have hs (k : ℕ) : Function.Injective (short k) := by
    rintro ⟨a, ⟨⟨⟨⟩, ha⟩, c⟩⟩ ⟨b, ⟨⟨⟨⟩, hb⟩, d⟩⟩ h
    have he := Subtype.ext_iff.mp (Sum.inl.inj h)
    cases he
    rfl
  have ht (k : ℕ) : Function.Injective (native k) := by
    rintro ⟨a, ⟨⟨⟩, ha⟩⟩ ⟨b, ⟨⟨⟩, hb⟩⟩ h
    have he := Subtype.ext_iff.mp (Sum.inl.inj h)
    cases he
    rfl
  have hp (k : ℕ) : Function.Injective (plane k) := by
    rintro ⟨a, ⟨u, ha⟩⟩ ⟨b, ⟨v, hb⟩⟩ h
    have he := Subtype.ext_iff.mp (Sum.inl.inj h)
    cases he
    rfl
  have he (k : ℕ) : Function.Injective (exc k) := by
    rintro ⟨i, ⟨⟨o, ho⟩, v, ⟨⟩⟩⟩ ⟨i', ⟨⟨o', ho'⟩, v', ⟨⟩⟩⟩ h
    have hv := Sum.inr.inj h
    cases hv
    rfl
  have hShort := branchMass_of_cutoffEmbedding (fun z => ‖joint z‖)
    (fun _ => norm_nonneg _) hJoint short hs
  have hTorus := branchMass_of_cutoffEmbedding (fun z => ‖joint z‖)
    (fun _ => norm_nonneg _) hJoint native ht
  have hPlane := branchMass_of_cutoffEmbedding (fun z => ‖joint z‖)
    (fun _ => norm_nonneg _) hJoint plane hp
  have hExc := branchMass_of_cutoffEmbedding (fun z => ‖joint z‖)
    (fun _ => norm_nonneg _) hJoint exc he
  suffices h : ‖t - main‖ ≤ Bcut + Bcut + Bcut + Bcut + Bomit by
    exact h.trans_eq (by ring)
  refine physicalT3_nativeUV_cutoffDefect_le_of_branchMasses
    D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r himage e hj fast hC hR B₀ hshortImage hbare hMass
    Bcut Bcut Bcut Bcut Bomit ?_ ?_ ?_ ?_ ho
  · simpa only [joint, short, physicalVacuumTreeSplitCutoffRow, physicalVacuumTreeSplitRow,
      Fin.zero_ne_one, ite_false, neg_one_mul, norm_neg] using hShort
  · simpa only [joint, native, physicalVacuumTreeSplitCutoffRow, physicalVacuumTreeSplitRow,
      Fin.zero_ne_one, ite_false, neg_one_mul, norm_neg] using hTorus
  · simpa only [joint, plane, physicalVacuumTreeSplitCutoffRow, physicalVacuumTreeSplitRow,
      Fin.zero_ne_one, ite_false, one_mul, norm_neg] using hPlane
  · simpa only [joint, exc, physicalVacuumTreeSplitCutoffRow, physicalVacuumExceptionalCutoffRow,
      Fin.zero_ne_one, ite_false, neg_one_mul, norm_neg] using hExc

end TiltedIsing.Impl.RG.Packet3
