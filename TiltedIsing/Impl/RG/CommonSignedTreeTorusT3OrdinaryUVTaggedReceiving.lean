-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVTaggedPullback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVTaggedCorrection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVOutgoingSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveGeometry
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # The four common receiving tests for the tagged UV coefficient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Put the four ordered native receiving functionals on a single
four-generator test space. A repeated test remains a repeated column
of the exterior determinant. -/
@[expose] noncomputable def physicalT3UVQuarticReceivingTest
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (α : Fin 4 → Fin 4) (x : Fin 4 → Q[T]) : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace 2 where
  toFun v j := physicalT3AssignedSiteReadout G v (α j) (x j)
  map_add' v w := by
    ext j
    simp only [physicalT3AssignedSiteReadout, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [add_mul]
  map_smul' c v := by
    ext j
    simp only [physicalT3AssignedSiteReadout, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [mul_assoc]

private theorem wedge_cast {M : Type*} [AddCommGroup M] [Module ℂ M]
    {k l : ℕ} (h : k = l) (v : Fin k → M) :
    ExteriorAlgebra.ιMulti ℂ l (v ∘ Fin.cast h.symm) = ExteriorAlgebra.ιMulti ℂ k v := by
  subst l
  rfl

private theorem shellMoment_quarticCoord_eq_emitted
    {n m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (v : Fin 4 → GeneratorSpace n) (I : Finset (Fin (2*d))) (hI : I.card = 4) :
    (monomialBasis d).coord I (finiteVolumeShellMoment C L E (ExteriorAlgebra.ιMulti ℂ 4 v)) =
      (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4 (E ∘ v)) := by
  classical
  let left (i : Fin 4) : GeneratorSpace m × GeneratorSpace d := (L (v i), 0)
  let right (i : Fin 4) : GeneratorSpace m × GeneratorSpace d := (0, E (v i))
  let test := (monomialBasis d).coord I
  unfold finiteVolumeShellMoment
  have hvec : L.prod E ∘ v = left + right := by
    funext i
    ext <;> simp [left, right]
  rw [ExteriorAlgebra.map_apply_ιMulti, hvec]
  change test (externalCovarianceFunctional C (ExteriorAlgebra.ιMulti ℂ 4 (left + right))) = _
  rw [AlternatingMap.map_add_univ, map_sum, map_sum, Finset.sum_eq_single (∅ : Finset (Fin 4))]
  · simp only [Finset.piecewise_empty]
    have hl : ExteriorAlgebra.ιMulti ℂ 4 right =
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d))
          (ExteriorAlgebra.ιMulti ℂ 4 (E ∘ v)) := by
      rw [ExteriorAlgebra.map_apply_ιMulti]
      congr 1
    rw [hl, ← one_mul (ExteriorAlgebra.map _ _), ← map_one (ExteriorAlgebra.map
      (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace d))), externalCovarianceFunctional_separated]
    simp only [Reference.TwoBlock.gaussianCovarianceFunctional_one', one_smul, test]
  · intro S _ hS
    have hc : S.card + Sᶜ.card = 4 := by simp
    let ec : (↥Sᶜ) ≃ {i : Fin 4 // i ∉ S} :=
      Equiv.subtypeEquivRight fun _ => Finset.mem_compl
    let e : Equiv.Perm (Fin 4) := (finCongr hc.symm).trans (finSumFinEquiv.symm.trans
      (((S.orderIsoOfFin rfl).toEquiv.sumCongr ((Sᶜ.orderIsoOfFin rfl).toEquiv.trans ec)).trans
        (Equiv.sumCompl (· ∈ S))))
    let a : Fin S.card → GeneratorSpace m := fun i => L (v (S.orderEmbOfFin rfl i))
    let b : Fin Sᶜ.card → GeneratorSpace d := fun i => E (v (Sᶜ.orderEmbOfFin rfl i))
    have hp : (S.piecewise left right) ∘ e =
        Fin.append ((LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace d)) ∘ a)
          ((LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d)) ∘ b) ∘ Fin.cast hc.symm := by
      have ha (k : Fin (S.card + Sᶜ.card)) :
          (S.piecewise left right) (e (Fin.cast hc k)) =
            Fin.append ((LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace d)) ∘ a)
              ((LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d)) ∘ b) k := by
        refine Fin.addCases ?_ ?_ k
        · intro j
          simp [e, a, left, Finset.piecewise, Finset.orderEmbOfFin_mem]
        · intro j
          have hm : Sᶜ.orderEmbOfFin rfl j ∉ S :=
            Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)
          simp [e, ec, b, right, Finset.piecewise, hm]
      funext i
      simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using ha (Fin.cast hc.symm i)
    have hpw : ExteriorAlgebra.ιMulti ℂ 4 ((S.piecewise left right) ∘ e) =
        ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace d))
          (ExteriorAlgebra.ιMulti ℂ S.card a) *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d))
          (ExteriorAlgebra.ιMulti ℂ Sᶜ.card b) := by
      rw [hp, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
        ExteriorAlgebra.ιMulti_mul_ιMulti, wedge_cast hc]
    have hz : test (externalCovarianceFunctional C
        (ExteriorAlgebra.ιMulti ℂ 4 ((S.piecewise left right) ∘ e))) = 0 := by
      rw [hpw, externalCovarianceFunctional_separated, map_smul]
      have hne : Sᶜ.card ≠ I.card := by
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        omega
      rw [show test (ExteriorAlgebra.ιMulti ℂ Sᶜ.card b) = 0 from
        monomialBasis_repr_eq_zero_of_mem_exteriorPower _
          (ExteriorAlgebra.ιMulti_range ℂ _ ⟨b, rfl⟩) _ hne, smul_zero]
    rw [AlternatingMap.map_perm] at hz
    apply (smul_eq_zero_iff_eq (Equiv.Perm.sign e)).mp
    simpa only [Units.smul_def, map_zsmul] using hz
  · simp

/-- Test a tagged quartic monomial with the same four quotient-site
functionals as the native torus fibre. The pure degree-four term is
the determinant of the four plane emitted columns tested at these
exact receiving sites. -/
theorem physicalT3_taggedUVQuartic_receivingDeriv_of_cutoffZero
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (α : Fin 4 → Fin 4) (x : Fin 4 → Q[T]) {n m : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ)
    (gridEmit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace G.modes)
    (v : Fin 4 → GeneratorSpace n) (p : ℂ) (hA : (1 + J.transpose * C).det ≠ 0) :
    let test := physicalT3UVQuarticReceivingTest G α x
    let emit := test.comp gridEmit
    let P := p • ExteriorAlgebra.ιMulti ℂ 4 v
    let L := firstStepGaussianLinearGeneratorMap b w
    let R := firstStepGaussianLinearGeneratorMap ((1 + C * J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((1 + J.transpose * C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let M (u : ℂ) := finiteVolumeShellMoment 0 LinearMap.id emit
      (finiteVolumeShellMoment C LinearMap.id LinearMap.id
        (finiteVolumeShellMoment fast LinearMap.id L (1 + u • P) * bilinearExp m J))
    let A (i j : Fin 4) := physicalT3AssignedSiteReadout G (gridEmit (R (L (v i)))) (α j) (x j)
    HasDerivAt (fun u => (monomialBasis 2).coord Finset.univ
      (finiteVolumeConnectedInteraction ((grassmannScalarPart 2 (M u))⁻¹ • M u)))
      (p * (Matrix.of A).det) 0 := by
  intro test emit P L R M A
  have hP : GrassmannEven P := GrassmannEven.smul
    (grassmannEven_of_mem_exteriorPower (show Even 4 by decide)
      (ExteriorAlgebra.ιMulti_range ℂ _ ⟨v, rfl⟩)) p
  have hI : (Finset.univ : Finset (Fin (2*2))).card = 4 := by decide
  have h := physicalT3_taggedUVQuartic_deriv_of_cutoffZero fast C J b w emit P hP
    Finset.univ hI hA
  simp only [P, finiteVolumeShellMoment, map_smul, smul_eq_mul] at h
  change HasDerivAt _ (p * (monomialBasis 2).coord Finset.univ (finiteVolumeShellMoment _
    LinearMap.id ((emit.comp R).comp L) (ExteriorAlgebra.ιMulti ℂ 4 v))) 0 at h
  rwa [shellMoment_quarticCoord_eq_emitted _ _ _ _ _ hI, ← show topCoefficient 2 =
      (monomialBasis 2).coord Finset.univ from rfl, topCoefficient_ιMulti] at h

/-- Freeze the contracted factor at its principal value and compare with
the plane coefficient before removing any plane correction row. The
nonzero outgoing arrays are an explicit signed image contribution. -/
theorem physicalT3_ordinaryUVQuartic_principal_sub_plane_eq_allOutgoing_sub_image
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin 4 → Fin (Fintype.card X[T]) × Fin 2)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (α : Fin 4 → Fin 4) (x : Fin 4 → Q[T]) (B₀ t P : ℂ) :
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let A i := physicalT3AssignedSiteReadout G (L (physicalTorusOuterWordVector (p i))) (α i) (x i)
    let row (q : Fin 4 → X[T]) (γ : Fin 4 → Γ[T]) :=
      (Nat.factorial 4 : ℂ) * B₀ * ∏ i,
        physicalT3OuterSiteLine cut G.twist r (p i).2 (o (rgBerezinCoordinateIndex T (p i).1))
          (o (q i)) (γ i) * physicalT3UVReceivingCoefficient G S O 0 (p i).2 (q i) (α i) (x i)
    t * (∑ q, row q 0) - P =
      (t * ((Nat.factorial 4 : ℂ) * (B₀ * ∏ i, A i)) - P) -
        t * (∑ q, ∑' γ : {γ : Fin 4 → Γ[T] // γ ≠ 0}, row q γ.val) := by
  intro L A row
  have h := (physicalT3_ordinaryUVQuartic_outgoingImageSplit G S O cut r out p o ho α x B₀).2
  change (Nat.factorial 4 : ℂ) * (B₀ * ∏ i, A i) =
    (∑ q, row q 0) + ∑ q, ∑' γ : {γ : Fin 4 → Γ[T] // γ ≠ 0}, row q γ.val at h
  rw [h]
  ring

end TiltedIsing.Impl.RG.Packet3
