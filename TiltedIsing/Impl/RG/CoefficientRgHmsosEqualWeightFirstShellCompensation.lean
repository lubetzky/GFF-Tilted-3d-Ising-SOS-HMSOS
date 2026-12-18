-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellTest
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchedChart
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridClassComparison
public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganization
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # The compensating jet in the signed first-shell test -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The Fermi shift preserves the unit modulus of a physical torus twist. -/
theorem finiteVolumeBBFFlavorTwist_norm_eq_one
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (w : Fin 2) (x : ℤ × ℤ) : ‖finiteVolumeBBFFlavorTwist p θ w x‖ = 1 := by
  change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
  rw [norm_mul, hθ, mul_one]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Both charge signs give unit boundary phases on the physical shifted grid. -/
theorem finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one
    (Γ : AddSubgroup (ℤ × ℤ)) (p : Fin 2 → ℝ × ℝ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1) (a : Fin 4) (γ : Γ) :
    ‖finiteVolumeBBFGridRowPhase Γ (finiteVolumeBBFFlavorTwist p θ) a γ‖ = 1 := by
  unfold finiteVolumeBBFGridRowPhase
  split_ifs <;> simp [finiteVolumeBBFFlavorTwist_norm_eq_one p θ hθ]

/-- The black-first plus bilinear coordinate of a periodized kernel is its
bulk symbol with Fourier normalization one (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem JetKernel.periodizedChart_plusBilinear_coord
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (χ : AddChar Q[Γ] ℂ)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s)
    (hphase : ∀ a γ, ‖finiteVolumeBBFGridRowPhase Γ τ a γ‖ = 1) :
    let f : Fin 2 → Fin 4 × AddChar Q[Γ] ℂ := fun i => (jetQuadraticLabels 0 i, χ)
    let read := (monomialBasis d).coord (Finset.univ.image (finiteVolumeBBFGridBasisEquiv Γ grid ∘ f))
    let P := K.periodizedChart Γ (fun _ a i => finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1)
      (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ s hκ hρ hs hK
    read (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s P) =
      K.symbol 1 (jetQuadraticLabels 0) (fun _ => finiteVolumeBBFGridMomentum Γ τ (0, χ)) := by
  intro f read P
  have hf : Function.Injective f := fun _ _ h =>
    jetQuadraticLabels_injective 0 (congrArg Prod.fst h)
  have hd : 0 < 2 * d := by
    have h := Fintype.card_le_of_injective _ ((finiteVolumeBBFGridBasisEquiv Γ grid).injective.comp hf)
    simp only [Fintype.card_fin] at h
    omega
  let q i := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (f i).1, (f i).2)
  have hq : q = fun _ => finiteVolumeBBFGridMomentum Γ τ (0, χ) := by
    funext i
    have hflavor : infraredLabelFlavor (jetQuadraticLabels 0 i) = 0 := by
      fin_cases i <;> decide
    simp only [q, f, hflavor]
  have hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (Prod.fst ∘ f) q i) := by
    rw [hq]
    have hz : ∑ i, infraredPhysicalMomenta p (Prod.fst ∘ f)
        (fun _ => finiteVolumeBBFGridMomentum Γ τ (0, χ)) i = 0 := by
      simp [Fin.sum_univ_two, infraredPhysicalMomenta, infraredSignedMomentum, f,
        jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
    rw [hz]
    exact ⟨0, 0, by ext <;> simp⟩
  have h := finiteVolumeBBFGridChartPolynomial_normalizedCoord_sub_le_of_periodized
    K Γ τ hτ grid κ ρ s hκ hρ hs hK P f hf hd hrec hphase
    (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) (2 * (0 + 2)))
    (fun π m => finiteVolumeBBFGridWordMultiplier_norm_le Γ τ (f ∘ π) m hs)
  dsimp only at h
  rw [finiteVolumeBBFGrid_plusBilinear_normalization_eq_one Γ grid χ, div_one, sub_self, norm_zero,
    mul_zero] at h
  have he := sub_eq_zero.mp (norm_le_zero_iff.mp h)
  change read (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s P) =
    K.symbol 1 (jetQuadraticLabels 0) q at he
  exact hq ▸ he

/-- In the finite Fourier quadratic the same signed coordinate reads the
selected diagonal entry, with the black generator first (eq. (5.24) [`eq:physical-compensating-term`]). -/
theorem finiteVolumeBBFGrid_plusBilinear_coord_diagonal
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (χ : AddChar Q[Γ] ℂ) (u : Fin d → ℂ) :
    let f : Fin 2 → Fin 4 × AddChar Q[Γ] ℂ := fun i => (jetQuadraticLabels 0 i, χ)
    let read := (monomialBasis d).coord (Finset.univ.image (finiteVolumeBBFGridBasisEquiv Γ grid ∘ f))
    read (bilinearForm d (movingSlowJetKernel u)) = u (grid.symm (0, χ)) := by
  classical
  intro f read
  let i := grid.symm (0, χ)
  let black (j : Fin d) : Fin (2 * d) := j.castLE (by omega)
  let white (j : Fin d) : Fin (2 * d) := ⟨d + j.val, by omega⟩
  let g (j : Fin d) : Fin 2 → Fin (2 * d) := ![black j, white j]
  let S (j : Fin d) := Finset.univ.image (g j)
  have hf : finiteVolumeBBFGridBasisEquiv Γ grid ∘ f = g i := by
    funext j
    fin_cases j <;> simp [finiteVolumeBBFGridBasisEquiv, f, i, g, black, white,
      jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
  have hpair (j : Fin d) : pair j j = monomialBasis d (S j) := by
    have hj : StrictMono (g j) := Fin.strictMono_iff_lt_succ.mpr (by
      intro k
      fin_cases k
      change j.val < d + j.val
      omega)
    have hcard : (S j).card = 2 := by simp [S, Finset.card_image_of_injective _ hj.injective]
    have hmem k : g j k ∈ S j := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ hcard,
      ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change pair j j =
      ExteriorAlgebra.ιMulti ℂ 2
        ((Pi.basisFun ℂ (Fin (2 * d))) ∘ (S j).orderEmbOfFin hcard)
    rw [← Finset.orderEmbOfFin_unique hcard hmem hj]
    simp [pair, psiB, psiW, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail,
      Pi.basisFun_apply, g, black, white]
  have hinj : Function.Injective S := by
    intro j k h
    have hj : black j ∈ S k := h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hj
    fin_cases l
    · exact Fin.ext (congrArg Fin.val hl).symm
    · have he : d + k.val = j.val := congrArg Fin.val hl
      omega
  have hrow (j : Fin d) :
      ∑ k, movingSlowJetKernel u j k • pair j k = u j • pair j j := by
    rw [Finset.sum_eq_single j]
    · simp [movingSlowJetKernel]
    · intro k _ hk
      simp [movingSlowJetKernel, Matrix.diagonal_apply_ne _ (Ne.symm hk)]
    · simp
  have hread : read = (monomialBasis d).coord (S i) := by simp [read, hf, S]
  rw [hread, bilinearForm]
  simp_rw [hrow, map_sum, map_smul, hpair]
  rw [Finset.sum_eq_single i]
  · simp [i]
  · intro j _ hj
    simp [Module.Basis.coord_apply, Ne.symm (fun h => hj (hinj h))]
  · simp

/-- On the symmetric HMSOS chart the periodized compensated seed adds the
same physical plus jet as the finite diagonal correction. Consequently the
projected finite-to-periodized seed defect at this coordinate reduces to
the uncorrected interaction. The black inverse volume cancels before the
comparison (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosEqualWeight_projectedSeed_compensatingCoord
    {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c)
    (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData)
    (hsD : D.shell.dStar = A.s) (U : JetKernel D.shell.p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (χ : AddChar Q[Γ] ℂ)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hU : U.FiniteAt κ ρ D.shell.dStar.val) (F : Algebra d) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    grid.symm (0, χ) ∈ finiteVolumeAdaptedActiveModes D 1
      (finiteVolumeBBFGridMomentum Γ τ ∘ grid) →
    let hphase := finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p θ hθ
    let s := D.shell.dStar.val
    let compensated := coefficientRgCompensatedInitialInteraction U s y.val
    let f : Fin 2 → Fin 4 × AddChar Q[Γ] ℂ := fun i => (jetQuadraticLabels 0 i, χ)
    let read := (monomialBasis d).coord (Finset.univ.image (finiteVolumeBBFGridBasisEquiv Γ grid ∘ f))
    let P := finiteVolumeActiveModeProjection
      (finiteVolumeAdaptedActiveModes D 1 (finiteVolumeBBFGridMomentum Γ τ ∘ grid))
    let pol (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) :=
      ExteriorAlgebra.map P (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s
        (K.periodizedChart Γ (fun _ a i => finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1)
          (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ s hκ hρ D.shell.dStar.property hK))
    let Q := bilinearForm d (movingSlowJetKernel fun i =>
      movingSlowPhysicalModeJet (sourceFastSetup A.fastFamily y) (grid i).1
        (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    read (ExteriorAlgebra.map P (F + Q)) -
        read (pol compensated (hU.add (JetKernel.localize_finiteAt _ _ _ _ _) D.shell.dStar.property.le)) =
      read (ExteriorAlgebra.map P F) - read (pol U hU) := by
  intro τ hactive hphase s compensated f read P pol Q
  have hτ : ∀ w x, ‖τ w x‖ = 1 := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  let J := JetKernel.localize D.shell.p s (coefficientRgCompensatingJet y.val)
  let q := finiteVolumeBBFGridMomentum Γ τ (0, χ)
  let B := finiteVolumeAdaptedActiveModes D 1 (finiteVolumeBBFGridMomentum Γ τ ∘ grid)
  let e := finiteVolumeBBFGridBasisEquiv Γ grid
  let b := Pi.basisFun ℂ (Fin (2 * d))
  let S := Finset.univ.image (e ∘ f)
  have hS : ∀ i ∈ S, P (b i) = b i := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    change P (b (e (f j))) = b (e (f j))
    fin_cases j
    · change P (b (e (f 0))) = b (e (f 0))
      have hb : b (e (f 0)) = blackVector (grid.symm (0, χ)) := by
        simp [b, e, f, finiteVolumeBBFGridBasisEquiv, jetQuadraticLabels, jetBlackLabel,
          infraredLabelFlavor, Pi.basisFun_apply, blackVector]
      rw [hb]
      simp [P, hactive]
    · change P (b (e (f 1))) = b (e (f 1))
      have hw : b (e (f 1)) = whiteVector (grid.symm (0, χ)) := by
        simp [b, e, f, finiteVolumeBBFGridBasisEquiv, jetQuadraticLabels, jetWhiteLabel,
          infraredLabelFlavor, Pi.basisFun_apply, whiteVector]
      rw [hw]
      simp [P, hactive]
  have hread (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) :
      read (pol K hK) = K.symbol 1 (jetQuadraticLabels 0) (fun _ => q) := by
    unfold pol
    rw [show read = (monomialBasis d).coord S from rfl,
      finiteVolumeActiveModeProjection_preserves_coord B S hS]
    exact K.periodizedChart_plusBilinear_coord Γ τ hτ grid χ κ ρ s hκ hρ D.shell.dStar.property hK hphase
  have hJ : J.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hcomp : compensated.FiniteAt κ ρ s := hU.add hJ D.shell.dStar.property.le
  let j := movingSlowPhysicalModeJet (sourceFastSetup A.fastFamily y) 0 q
  have hjet : J.symbol 1 (jetQuadraticLabels 0) (fun _ => q) = j := by
    unfold J j
    rw [JetKernel.localize_quadratic_symbol]
    simp [movingSlowPhysicalModeJet, physicalDispersionChartJet, physicalDispersionJetPlus,
      coefficientRgCompensatingJet, Fin.sum_univ_two, jetMomentumCoordinate, s, hsD, add_assoc]
    rfl
  have hbulk : read (pol compensated hcomp) = read (pol U hU) + j := by
    calc
      read (pol compensated hcomp) = (U.add J).symbol 1 (jetQuadraticLabels 0) (fun _ => q) :=
        hread compensated hcomp
      _ = U.symbol 1 (jetQuadraticLabels 0) (fun _ => q) + j := by
        rw [hU.symbol_add hJ hκ hρ D.shell.dStar.property 0, hjet]
      _ = _ := by rw [hread U hU]
  have hfinite : read (ExteriorAlgebra.map P Q) = j := by
    rw [show read = (monomialBasis d).coord S from rfl,
      finiteVolumeActiveModeProjection_preserves_coord B S hS]
    simpa only [S, e, Q, j, q, Equiv.apply_symm_apply] using
      finiteVolumeBBFGrid_plusBilinear_coord_diagonal Γ grid χ
        (fun i => movingSlowPhysicalModeJet (sourceFastSetup A.fastFamily y) (grid i).1
          (finiteVolumeBBFGridMomentum Γ τ (grid i)))
  change _ - read (pol compensated hcomp) = _
  rw [map_add, map_add, hbulk, hfinite, add_sub_add_right_eq_sub]

end TiltedIsing.Impl.RG
