-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVTaggedPullback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinaryPrimitive
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneUVLocalFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlaneWindow
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-! # The signed sextic self contraction on a finite section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 MeasureTheory

private theorem sexticWedge_cast {M : Type*} [AddCommGroup M] [Module ℂ M]
    {k l : ℕ} (h : k = l) (v : Fin k → M) :
    ExteriorAlgebra.ιMulti ℂ l (v ∘ Fin.cast h.symm) = ExteriorAlgebra.ιMulti ℂ k v := by
  subst l
  rfl

/-- A quartic coordinate of a sextic shell moment keeps precisely the choices of two contracted occurrences, with the original wedge order. -/
theorem physicalT3_sexticQuarticCoord_eq_pairSum {n m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (v : Fin 6 → GeneratorSpace n) (I : Finset (Fin (2*d))) (hI : I.card = 4) :
    let left (i : Fin 6) : GeneratorSpace m × GeneratorSpace d := (L (v i), 0)
    let right (i : Fin 6) : GeneratorSpace m × GeneratorSpace d := (0, E (v i))
    let test := (monomialBasis d).coord I
    test (finiteVolumeShellMoment C L E (ExteriorAlgebra.ιMulti ℂ 6 v)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 2),
        test (externalCovarianceFunctional C (ExteriorAlgebra.ιMulti ℂ 6 (S.piecewise left right))) := by
  intro left right test
  classical
  unfold finiteVolumeShellMoment
  have hvec : L.prod E ∘ v = left + right := by
    funext i
    ext <;> simp [left, right]
  rw [ExteriorAlgebra.map_apply_ιMulti, hvec]
  change test (externalCovarianceFunctional C (ExteriorAlgebra.ιMulti ℂ 6 (left + right))) = _
  rw [AlternatingMap.map_add_univ, map_sum, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs with hS
  · rfl
  · have hc : S.card + Sᶜ.card = 6 := by simp
    let ec : (↥Sᶜ) ≃ {i : Fin 6 // i ∉ S} :=
      Equiv.subtypeEquivRight fun _ => Finset.mem_compl
    let e : Equiv.Perm (Fin 6) := (finCongr hc.symm).trans (finSumFinEquiv.symm.trans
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
    have hpw : ExteriorAlgebra.ιMulti ℂ 6 ((S.piecewise left right) ∘ e) =
        ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace d))
          (ExteriorAlgebra.ιMulti ℂ S.card a) *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d))
          (ExteriorAlgebra.ιMulti ℂ Sᶜ.card b) := by
      rw [hp, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
        ExteriorAlgebra.ιMulti_mul_ιMulti, sexticWedge_cast hc]
    have hz : test (externalCovarianceFunctional C
        (ExteriorAlgebra.ιMulti ℂ 6 ((S.piecewise left right) ∘ e))) = 0 := by
      rw [hpw, externalCovarianceFunctional_separated, map_smul]
      have hne : Sᶜ.card ≠ I.card := by
        omega
      rw [show test (ExteriorAlgebra.ιMulti ℂ Sᶜ.card b) = 0 from
        monomialBasis_repr_eq_zero_of_mem_exteriorPower _
          (ExteriorAlgebra.ιMulti_range ℂ _ ⟨b, rfl⟩) _ hne, smul_zero]
    rw [AlternatingMap.map_perm] at hz
    apply (smul_eq_zero_iff_eq (Equiv.Perm.sign e)).mp
    simpa only [Units.smul_def, map_zsmul] using hz

/-- For the ordered first black and white slots, the two covariances contribute additively and leave the four remaining fields in order. -/
theorem physicalT3_sexticPairFirst_eq_add_covariance {n d : ℕ} (fast K : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
    (y : Fin 4 → GeneratorSpace d) :
    let left := LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)
    let right := LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)
    let six := Fin.append (left ∘ ![blackVector i, whiteVector j]) (right ∘ y)
    externalCovarianceFunctional (fast + K) (ExteriorAlgebra.ιMulti ℂ 6 six) =
      fast i j • ExteriorAlgebra.ιMulti ℂ 4 y + K i j • ExteriorAlgebra.ιMulti ℂ 4 y := by
  intro left right six
  have hp : ExteriorAlgebra.ιMulti ℂ 2 ![blackVector i, whiteVector j] = pair i j := by
    simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    rfl
  have hx : ExteriorAlgebra.ιMulti ℂ 6 six =
      ExteriorAlgebra.map left (pair i j) * ExteriorAlgebra.map right (ExteriorAlgebra.ιMulti ℂ 4 y) := by
    rw [← hp, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
  rw [hx, externalCovarianceFunctional_separated]
  have hpair : gaussianCovarianceFunctional (fast + K) (pair i j) = (fast + K) i j := by
    simpa [Matrix.det_fin_one] using gaussianCovarianceFunctional_pairWord (fast + K)
      (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  rw [hpair, Matrix.add_apply, add_smul]


/-- Extract any ordered black and white pair from the six occurrences.
The permutation sends the two contracted slots to the front and fixes
the prescribed order of the four outputs in the receiving wedge. -/
theorem physicalT3_sexticPair_test_eq_of_orderedSlots
    {n d : ℕ} (Δ : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
    (σ : Equiv.Perm (Fin 6))
    (v : Fin 6 → GeneratorSpace n × GeneratorSpace d)
    (y : Fin 4 → GeneratorSpace d)
    (h0 : v (σ 0) = (blackVector i, 0))
    (h1 : v (σ 1) = (whiteVector j, 0))
    (hy : ∀ a, v (σ (Fin.natAdd 2 a)) = (0, y a))
    (test : Algebra d →ₗ[ℂ] ℂ) :
    (Equiv.Perm.sign σ : ℂ) * test
        (externalCovarianceFunctional Δ (ExteriorAlgebra.ιMulti ℂ 6 v)) =
      Δ i j * test (ExteriorAlgebra.ιMulti ℂ 4 y) := by
  let left := LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)
  let right := LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)
  let u := Fin.append (left ∘ ![blackVector i, whiteVector j]) (right ∘ y)
  have hu : v ∘ σ = u := by
    funext a
    refine Fin.addCases (m := 2) (n := 4) ?_ ?_ a
    · intro b
      fin_cases b
      · exact h0
      · exact h1
    · intro b
      simpa only [u, Function.comp_apply, Fin.append_right, right, LinearMap.inr_apply] using hy b
  have hw := (ExteriorAlgebra.ιMulti ℂ 6).map_perm v σ
  rw [hu] at hw
  have hpair := physicalT3_sexticPairFirst_eq_add_covariance (0 : Matrix (Fin n) (Fin n) ℂ) Δ i j y
  change externalCovarianceFunctional (0 + Δ) (ExteriorAlgebra.ιMulti ℂ 6 u) = _ at hpair
  simp only [zero_add, Matrix.zero_apply, zero_smul] at hpair
  have ht := congrArg (fun z => test (externalCovarianceFunctional Δ z)) hw
  simp only [hpair, Units.smul_def, map_zsmul, map_smul] at ht
  simpa only [zsmul_eq_mul, smul_eq_mul] using ht.symm

/-- At one tagged sextic primitive, the normalized cutoff-zero readout keeps the signed two-slot contraction sum on the absorbed section. -/
theorem physicalT3_taggedUVSextic_deriv_eq_pairSum_of_cutoffZero {n m d : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C J : Matrix (Fin m) (Fin m) ℂ) (b w : Fin n → Fin m → ℂ)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (v : Fin 6 → GeneratorSpace n)
    (I : Finset (Fin (2*d))) (hI : I.card = 4) (hA : (1 + J.transpose * C).det ≠ 0) :
    let L := firstStepGaussianLinearGeneratorMap b w
    let K := C * (1 + J.transpose * C)⁻¹
    let R := firstStepGaussianLinearGeneratorMap ((1 + C * J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((1 + J.transpose * C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let site := fast + Matrix.of (fun i j => ∑ k, ∑ l, b i k * K k l * w j l)
    let out := (emit.comp R).comp L
    let P := ExteriorAlgebra.ιMulti ℂ 6 v
    let M (u : ℂ) := finiteVolumeShellMoment 0 LinearMap.id emit
      (finiteVolumeShellMoment C LinearMap.id LinearMap.id
        (finiteVolumeShellMoment fast LinearMap.id L (1 + u • P) * bilinearExp m J))
    let left (i : Fin 6) : GeneratorSpace n × GeneratorSpace d := (v i, 0)
    let right (i : Fin 6) : GeneratorSpace n × GeneratorSpace d := (0, out (v i))
    let test := (monomialBasis d).coord I
    HasDerivAt (fun u => test (finiteVolumeConnectedInteraction
      ((grassmannScalarPart d (M u))⁻¹ • M u)))
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 2),
        test (externalCovarianceFunctional site (ExteriorAlgebra.ιMulti ℂ 6 (S.piecewise left right)))) 0 := by
  intro L K R site out P M left right test
  have hP : GrassmannEven P := grassmannEven_of_mem_exteriorPower (show Even 6 by decide)
    (ExteriorAlgebra.ιMulti_range ℂ _ ⟨v, rfl⟩)
  have hh := physicalT3_taggedUVQuartic_deriv_of_cutoffZero fast C J b w emit P hP I hI hA
  change HasDerivAt _ (test (finiteVolumeShellMoment site LinearMap.id out P)) 0 at hh
  exact (physicalT3_sexticQuarticCoord_eq_pairSum site LinearMap.id out v I hI) ▸ hh

/-- The single contracted pair at a unary sextic vertex is the residual pairing multiplied by the original Wick sign. -/
theorem physicalT3_unarySexticOnePairChannel_eq_pairing
    (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 4)) (C : Matrix (Fin 1) (Fin 1) ℂ)
    (S : Finset (ForestPair (Fin 1))) (hS : S ∈ wickSpanningTrees (V := Fin 1))
    (c : ContractionHistory 1 S.toList.length) :
    renormalizedVertexBBFChannel a C S c = a.wickSign * C 0 0 := by
  have hcard := wickSpanningTrees_card hS
  have h0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
  have hr : S.toList.length = 0 := by simp [h0]
  have hEmpty {r : ℕ} (h : r = 0) (c' : ContractionHistory 1 r) :
      contractionHistorySign c' = 1 ∧ contractionCovarianceProduct C c' = 1 := by
    subst r
    exact ⟨rfl, rfl⟩
  obtain ⟨hsign, hc⟩ := hEmpty hr c
  let e := finCongr (show 1 - S.toList.length = 1 by simp [hr])
  have hdet (t : S → ℝ) : (wickResidualMatrix S a.blackVertex a.whiteVertex C t c).det = C 0 0 := by
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, wickResidualMatrix]
    rw [Subsingleton.elim (a.blackVertex _) (a.whiteVertex _), forestInterpolation_diag]
    simp only [Complex.ofReal_one, one_mul]
    congr 1 <;> apply Subsingleton.elim
  simp only [renormalizedVertexBBFChannel, hc, hsign,
    Units.val_one, Int.cast_one, mul_one, hdet, renormalizedExternalVectors_monomial,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hvol : volume (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  rw [setIntegral_const]
  simp [measureReal_def, hvol]
/-- The independent plane self vertex retains its permutation and Wick signs, the inverse sextic factorial, and the ordered lower covariance entry. -/
theorem physicalT3_planeSexticSelf_vertexFactor_eq_pairing
    {a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 4)}
    {S : Finset (Fin (1 + 1) → JetLeg × Pt)}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (v : PhysicalT3ProductionVertex a [] S) (ha : (a.words 0).length = 6) :
    physicalT3PlaneVertexFactor g v =
      ((Equiv.Perm.sign v.2.1 : ℂ) * a.wickSign / (Nat.factorial 6 : ℂ)) *
        g (v.2.2.1.val 0) (v.2.2.1.val 1) := by
  rw [physicalT3PlaneVertexFactor, physicalT3_unarySexticOnePairChannel_eq_pairing _ _ _ v.2.2.2.1.property]
  have hf (i : Fin 1) : (subword ([] : SourceWord) v.1 i).length = 0 := rfl
  have hlen (i : Fin 1) : (a.words i).length = 6 := (Subsingleton.elim i 0) ▸ ha
  have hnorm : jetKernelOneStepDatumNormalization a = (24 : ℂ) / 720 := by
    simp [jetKernelOneStepDatumNormalization, hlen, Nat.factorial]
  rw [hnorm]
  simp only [jetKernelOneStepCovariance, show Fin.castAdd 1 (0 : Fin 1) = 0 from rfl,
    show Fin.natAdd 1 (0 : Fin 1) = 1 from rfl]
  norm_num [physicalT3CutoffVertexFactor, hf, Nat.factorial]
  ring

end TiltedIsing.Impl.RG.Packet3
