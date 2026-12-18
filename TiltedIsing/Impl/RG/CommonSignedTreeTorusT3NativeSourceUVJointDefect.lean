-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVPrincipalDefect
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVOrderSum
import Mathlib.Tactic

/-! # Joint split mass of the signed ultraviolet scalar defect -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical FirstSourceGaussianBanach NNReal

private theorem sumBranchMass {I J : Type*} (f : I → ℂ) (g : J → ℂ) {A B : ℝ}
    (hf : Summable (fun i => ‖f i‖) ∧ (∑' i, ‖f i‖) ≤ A)
    (hg : Summable (fun j => ‖g j‖) ∧ (∑' j, ‖g j‖) ≤ B) :
    Summable (fun z => ‖Sum.elim f g z‖) ∧ (∑' z, ‖Sum.elim f g z‖) ≤ A + B := by
  let h := fun z => ‖Sum.elim f g z‖
  have hs : Summable h := Summable.sum h hf.1 hg.1
  refine ⟨hs, ?_⟩
  calc
    _ = (∑' i, ‖f i‖) + (∑' j, ‖g j‖) := Summable.tsum_sum (f := h) hf.1 hg.1
    _ ≤ _ := add_le_add hf.2 hg.2

private theorem cutoffDefect_le_of_groupedMass {F : ℕ → Type*}
    {I₁ I₂ I₃ I₄ I₅ : Type*} (row : (Σ k, F k) → ℂ)
    (f₁ : I₁ → ℂ) (f₂ : I₂ → ℂ) (f₃ : I₃ → ℂ) (f₄ : I₄ → ℂ) (f₅ : I₅ → ℂ)
    (split : (Σ k, F k) ≃ I₁ ⊕ (I₂ ⊕ (I₃ ⊕ (I₄ ⊕ I₅))))
    (matchRow : ∀ z, row z =
      Sum.elim f₁ (Sum.elim f₂ (Sum.elim f₃ (Sum.elim f₄ f₅))) (split z))
    (x : ℕ → ℂ) (t : ℂ) (hx : HasSum x t) (hrow : ∀ k, HasSum (fun i => row ⟨k,i⟩) (x k))
    (Bs Bt Bp Be Bo : ℝ)
    (hs : Summable (fun z => ‖f₁ z‖) ∧ (∑' z, ‖f₁ z‖) ≤ Bs)
    (hq : Summable (fun z => ‖f₂ z‖) ∧ (∑' z, ‖f₂ z‖) ≤ Bt)
    (hl : Summable (fun z => ‖f₃ z‖) ∧ (∑' z, ‖f₃ z‖) ≤ Bp)
    (he : Summable (fun z => ‖f₄ z‖) ∧ (∑' z, ‖f₄ z‖) ≤ Be)
    (ho : Summable (fun z => ‖f₅ z‖) ∧ (∑' z, ‖f₅ z‖) ≤ Bo) :
    ‖t‖ ≤ Bs + Bt + Bp + Be + Bo := by
  let grouped := Sum.elim f₁ (Sum.elim f₂ (Sum.elim f₃ (Sum.elim f₄ f₅)))
  have g₁ := sumBranchMass f₄ f₅ he ho
  have g₂ := sumBranchMass f₃ (Sum.elim f₄ f₅) hl g₁
  have g₃ := sumBranchMass f₂ (Sum.elim f₃ (Sum.elim f₄ f₅)) hq g₂
  have hg := sumBranchMass f₁ (Sum.elim f₂ (Sum.elim f₃ (Sum.elim f₄ f₅))) hs g₃
  have hn : Summable (fun z => ‖row z‖) := by
    apply (split.summable_iff.mpr hg.1).congr
    intro z
    exact (congrArg norm (matchRow z)).symm
  have hsum : (∑' z, row z) = t := by
    rw [hn.of_norm.tsum_sigma]
    exact (tsum_congr fun k => (hrow k).tsum_eq).trans hx.tsum_eq
  rw [← hsum]
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  have hnorm : (∑' z, ‖row z‖) = ∑' i, ‖grouped i‖ :=
    (tsum_congr fun z => congrArg norm (matchRow z)).trans (split.tsum_eq (fun i => ‖grouped i‖))
  rw [hnorm]
  calc
    _ ≤ Bs + (Bt + (Bp + (Be + Bo))) := hg.2
    _ = _ := by simp only [add_assoc]

/-- The five signed branch masses at cutoff zero bound the difference
between the based torus logarithm and the bare coefficient at the original
source positions. The condition on short lifts ensures the planar source
images removed from the comparison lie in the long or omitted branches.
Connected-order summation retains the original source labels and
factorials. See eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalT3_nativeUV_cutoffDefect_le_of_branchMasses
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
    let _R k (a : A k) :=
      ({_u : Unit // shortPred k a} × a.Change) ⊕
      ({_u : Unit // ¬ shortPred k a} ⊕ {u : a.Lifts hT // ¬ a.treeLength hT u < vacuumTreeSystole T / 4})
    let shortRow (z : Σ k, shortI k) :=
      physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j z.2.1 (z.2.1.shortestLift hT) z.2.2.2
    let torusRow (z : Σ k, torusI k) :=
      physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j z.2.1
    let planeRow (z : Σ k, planeI k) :=
      -physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j z.2.1 z.2.2.val
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let I k := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0
    let H k := Σ i : I k, Σ _ : {o : Fin (m+1) → Fin (k+1) //
      VacuumTorusAllocationIncident e o i.1 ∧ ¬ VacuumRegularInputs D i.1},
      VacuumFirstExceptionalEndpoint D i.1 × Unit
    let excRow (z : Σ k, H k) :=
      physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e z.2.1 z.2.2.1.val
    let K k := VacuumPositiveOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k
    let omitRow (z : Σ k, K k) :=
      -physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        z.2.1 z.2.2.1 z.2.2.2.1 j
    let read k := coefficientRgSourceTaylorReadout
      (fun X => physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j (k+1)) e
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
    ∀ Bshort Btorus Bplane Bexc Bomit : ℝ,
    (Summable (fun z => ‖shortRow z‖) ∧ (∑' z, ‖shortRow z‖) ≤ Bshort) →
    (Summable (fun z => ‖torusRow z‖) ∧ (∑' z, ‖torusRow z‖) ≤ Btorus) →
    (Summable (fun z => ‖planeRow z‖) ∧ (∑' z, ‖planeRow z‖) ≤ Bplane) →
    (Summable (fun z => ‖excRow z‖) ∧ (∑' z, ‖excRow z‖) ≤ Bexc) →
    (Summable (fun z => ‖omitRow z‖) ∧ (∑' z, ‖omitRow z‖) ≤ Bomit) →
    ‖t - main‖ ≤ Bshort + Btorus + Bplane + Bexc + Bomit := by
  intro j A hshortImage shortPred shortI torusI planeI R shortRow torusRow planeRow C I H excRow K omitRow read
    hbare ord aug t F original row main hMass Bs Bt Bp Be Bo hs hq hl he ho
  have ht : HasSum read t :=
    physicalT3_nativeUVSource_hasSum_siteOrders_of_discMass D β ξ hT G S O cut r e hj fast hC hR B₀ hMass
  let selected (z : F) := if z ∈ original then row z else 0
  have hSelected : Summable (fun z => ‖selected z‖) := (hbare j).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun z => by by_cases hz : z ∈ original <;> simp [selected, hz, row])
  have hMain : (∑' z, selected z) = main := by
    calc
      _ = ∑' z, original.indicator row z := tsum_congr fun z => by
        by_cases hz : z ∈ original <;> simp [selected, Set.indicator, hz]
      _ = _ := (tsum_subtype original row).symm
  have hp := (hMain ▸ hSelected.of_norm.hasSum).sigma (fun k => (hSelected.of_norm.sigma_factor k).hasSum)
  let pp (z : Σ k, planeI k) :=
    -(if z.2.2.val.val.2 = 0 then
      physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j z.2.1 z.2.2.val else 0)
  let oo (z : Σ k, K k) := if z.2.2.1.val.2 = 0 then omitRow z else 0
  have hpl (z) : ‖pp z‖ ≤ ‖planeRow z‖ := by
    by_cases h : z.2.2.val.val.2 = 0 <;> simp [pp, planeRow, h]
  have hom (z) : ‖oo z‖ ≤ ‖omitRow z‖ := by
    by_cases h : z.2.2.1.val.2 = 0 <;> simp [oo, h]
  have hpSum := hl.1.of_nonneg_of_le (fun z => norm_nonneg (pp z)) hpl
  have hoSum := ho.1.of_nonneg_of_le (fun z => norm_nonneg (oo z)) hom
  let B k := shortI k ⊕ (torusI k ⊕ (planeI k ⊕ (H k ⊕ K k)))
  let Split k := (Σ a, R k a) ⊕ (H k ⊕ K k)
  let equiv (k : ℕ) : B k ≃ Split k :=
    { toFun := fun
        | .inl ⟨a, h⟩ => .inl ⟨a, .inl h⟩
        | .inr (.inl ⟨a, h⟩) => .inl ⟨a, .inr (.inl h)⟩
        | .inr (.inr (.inl ⟨a, u⟩)) => .inl ⟨a, .inr (.inr u)⟩
        | .inr (.inr (.inr x)) => .inr x
      invFun := fun
        | .inl ⟨a, .inl h⟩ => .inl ⟨a, h⟩
        | .inl ⟨a, .inr (.inl h)⟩ => .inr (.inl ⟨a, h⟩)
        | .inl ⟨a, .inr (.inr u)⟩ => .inr (.inr (.inl ⟨a, u⟩))
        | .inr x => .inr (.inr (.inr x))
      left_inv := by rintro (⟨a,h⟩ | (⟨a,h⟩ | (⟨a,u⟩ | x))) <;> rfl
      right_inv := by rintro (⟨a,(h | (h | u))⟩ | x) <;> rfl }
  let term (k : ℕ) : B k → ℂ :=
    Sum.elim (fun z => shortRow ⟨k,z⟩) (Sum.elim (fun z => torusRow ⟨k,z⟩)
      (Sum.elim (fun z => pp ⟨k,z⟩) (Sum.elim (fun z => excRow ⟨k,z⟩) (fun z => oo ⟨k,z⟩))))
  let totalRow (z : Σ k, B k) := term z.1 z.2
  have hparts (k : ℕ) : HasSum (term k) (read k - ∑' i, selected ⟨k,i⟩) := by
    have h := (physicalT3_nativeUV_principalCutoffDefect_hasSum_of_bareMass
      D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r himage e k j (hshortImage k) hbare).2
    have h' := (equiv k).hasSum_iff.mpr h
    refine h'.congr_fun ?_
    rintro (⟨a,h⟩ | (⟨a,h⟩ | (⟨a,u⟩ | (x | z)))) <;> rfl
  let split : (Σ k, B k) ≃ (Σ k, shortI k) ⊕ ((Σ k, torusI k) ⊕
      ((Σ k, planeI k) ⊕ ((Σ k, H k) ⊕ (Σ k, K k)))) :=
    (Equiv.sigmaSumDistrib _ _).trans (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sigmaSumDistrib _ _).trans (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sigmaSumDistrib _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaSumDistrib _ _))))))
  have hMatch (z : Σ k, B k) : totalRow z =
      Sum.elim shortRow (Sum.elim torusRow (Sum.elim pp (Sum.elim excRow oo))) (split z) := by
    rcases z with ⟨k, (a | (a | (a | (a | a))))⟩ <;> rfl
  exact cutoffDefect_le_of_groupedMass totalRow shortRow torusRow pp excRow oo
    split hMatch _ _ (ht.sub hp) hparts Bs Bt Bp Be Bo hs hq
    ⟨hpSum, (hpSum.tsum_le_tsum hpl hl.1).trans hl.2⟩ he
    ⟨hoSum, (hoSum.tsum_le_tsum hom ho.1).trans ho.2⟩

end TiltedIsing.Impl.RG.Packet3
