-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedAndDiscarded
public import TiltedIsing.Impl.Transfer.WitnessEndpointTerminalPhysicalReadout
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # Site rows on the full terminal mode table -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
private theorem terminalSiteField_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (e : Fin m ↪ Fin d)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (α : Fin 4) (a : JetMultiIndex) (x : Q[Γ])
    (r B : ℝ) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hjet : ∀ i, ‖jetLegMultiplier α a (finiteVolumeBBFGridMomentum Γ τ (grid (e i)))‖ ≤ B) :
    let V : ℂ := Fintype.card Q[Γ]
    let g : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m :=
      firstStepGaussianLinearGeneratorMap
        (fun j i => if e i = j then V * (r : ℂ) else 0)
        (fun j i => if e i = j then (r : ℂ) else 0)
    (∑ j, ‖g (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α a x) j‖) ≤
      (m : ℝ) * B * r := by
  intro V g
  let w := infraredLabelFlavor α
  let γ i := (grid (e i)).2
  let amplitude (χ : AddChar Q[Γ] ℂ) :=
    jetLegMultiplier α a (finiteVolumeBBFGridMomentum Γ τ (w, χ)) * finiteVolumeBBFCharge α χ x
  let v (i : Fin m) := if α.val % 2 = 0 then blackVector i else whiteVector i
  have hV : V ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Q[Γ]))
  have hfield (χ : AddChar Q[Γ] ℂ) :
      g (finiteVolumeBBFGridField Γ grid α χ) =
        ∑ i, (if grid (e i) = (w, χ) then (r : ℂ) else 0) • v i := by
    have he (i : Fin m) : e i = grid.symm (w, χ) ↔ grid (e i) = (w, χ) :=
      grid.eq_symm_apply
    by_cases hα : α.val % 2 = 0
    · simp only [finiteVolumeBBFGridField, hα, ite_true, map_smul, g,
        firstStepGaussianLinearGeneratorMap_black, Finset.smul_sum, smul_smul, he, v, w]
      apply Finset.sum_congr rfl
      intro i _
      split
      · change (V⁻¹ * (V * (r : ℂ))) • blackVector i = _
        rw [← mul_assoc, inv_mul_cancel₀ hV, one_mul]
      · simp
    · simp only [finiteVolumeBBFGridField, hα, ite_false, g,
        firstStepGaussianLinearGeneratorMap_white, he, v, w]
  have hsum :
      g (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α a x) =
      ∑ i, (if (grid (e i)).1 = w then amplitude (γ i) * (r : ℂ) else 0) • v i := by
    simp only [finiteVolumeBBFSiteField, map_sum, map_smul, hfield, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (γ i)]
    · by_cases h : (grid (e i)).1 = w
      · have he : grid (e i) = (w, γ i) := Prod.ext h rfl
        simp [he, amplitude, w]
      · have he : grid (e i) ≠ (w, γ i) := fun hh => h (congrArg Prod.fst hh)
        simp [he, h, w]
    · intro χ _ hχ
      have he : grid (e i) ≠ (w, χ) := fun hh => hχ (congrArg Prod.snd hh).symm
      simp [he, w]
    · simp
  have hcoord (i : Fin m) (c : ℂ) : ∑ j, ‖(c • v i) j‖ = ‖c‖ := by
    have hp (k : Fin (2 * m)) : ∑ j, ‖(c • (Pi.single k 1 : GeneratorSpace m)) j‖ = ‖c‖ := by
      simp [Pi.smul_apply, Pi.single_apply, apply_ite]
    unfold v blackVector whiteVector
    split <;> exact hp _
  rw [hsum]
  calc
    _ ≤ ∑ j, ∑ i, ‖((if (grid (e i)).1 = w then amplitude (γ i) * (r : ℂ) else 0) • v i)
        (j : Fin (2 * m))‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.sum_apply]
      exact norm_sum_le _ _
    _ ≤ (m : ℝ) * B * r := by
      rw [Finset.sum_comm]
      simp only [hcoord]
      calc
        _ ≤ ∑ _ : Fin m, B * r := by
          apply Finset.sum_le_sum
          intro i _
          split_ifs with h
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
            apply mul_le_mul_of_nonneg_right _ hr
            have he : grid (e i) = (w, γ i) := Prod.ext h rfl
            dsimp only [amplitude, w]
            rw [norm_mul, AddChar.norm_apply, mul_one]
            exact he ▸ hjet i
          · simpa only [norm_zero] using mul_nonneg hB hr
        _ = _ := by simp [mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- For a balanced site word, the physical square-root rescaling can be
distributed equally between the two colours. The inclusion can contain
discarded modes that still contract, as well as the two selected modes
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
private theorem terminalSiteWord_eq
    (T : RGTorusShape) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (hcard : Fintype.card Q[Γ] = rgTorusVolume T) {d m n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (e : Fin m ↪ Fin d)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (hbal : InfraredBalancedLabels (fun i => (α i).1)) :
    let r := Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)
    let V : ℂ := Fintype.card Q[Γ]
    let g : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m :=
      firstStepGaussianLinearGeneratorMap
        (fun j i => if e i = j then V * (r : ℂ) else 0)
        (fun j i => if e i = j then (r : ℂ) else 0)
    let f := (diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id).comp
      (lastModeGridRestriction e)
    let ψ i := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
      (α i).1 (α i).2 (x i)
    ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti ℂ n ψ) =
      ExteriorAlgebra.ιMulti ℂ n (fun i => g (ψ i)) := by
  intro r V g f ψ
  let u : ℂ := Real.sqrt (rgTorusVolume T : ℝ)
  have hV : 0 < (rgTorusVolume T : ℝ) := by
    exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hV).ne'
  have hu₂ : u * u = V := by
    have h := Real.sq_sqrt hV.le
    rw [pow_two] at h
    dsimp only [u, V]
    rw [← Complex.ofReal_mul, h, hcard, Complex.ofReal_natCast]
  have hwhite : u * (r : ℂ) = (Real.sqrt (T.scale : ℝ) : ℂ) := by
    dsimp only [u, r]
    rw [← Complex.ofReal_mul, mul_comm, ← Real.sqrt_mul (by positivity),
      div_mul_cancel₀ _ hV.ne']
  have hblack : u⁻¹ * (V * (r : ℂ)) = (Real.sqrt (T.scale : ℝ) : ℂ) := by
    rw [← hu₂, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul, hwhite]
  have hb (j : Fin d) : f (blackVector j) = u⁻¹ • g (blackVector j) := by
    simp only [f, g, LinearMap.comp_apply, lastModeGridRestriction,
      firstStepGaussianLinearGeneratorMap_black, map_sum, map_smul, diracScalarGeneratorMap,
      LinearMap.smul_apply, gaussianGeneratorMap_black, id, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [hblack]
  have hw (j : Fin d) : f (whiteVector j) = u • g (whiteVector j) := by
    simp only [f, g, LinearMap.comp_apply, lastModeGridRestriction,
      firstStepGaussianLinearGeneratorMap_white, map_sum, map_smul, diracScalarGeneratorMap,
      LinearMap.smul_apply, gaussianGeneratorMap_white, id, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [hwhite]
  let scale i := if (α i).1.val % 2 = 0 then u⁻¹ else u
  have hψ (i : Fin n) : f (ψ i) = scale i • g (ψ i) := by
    simp only [ψ, finiteVolumeBBFSiteField, map_sum, map_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    dsimp only [finiteVolumeBBFGridField, scale]
    split_ifs
    · rw [map_smul, map_smul, hb]
      simp only [smul_smul]
      congr 1
      ring
    · rw [hw, smul_comm]
  have hprod : ∏ i, scale i = 1 := by
    have hcomplement : (Finset.univ.filter fun i => ¬ (α i).1.val % 2 = 0) =
        (Finset.univ.filter fun i => (α i).1.val % 2 = 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    change (Finset.univ.filter fun i => (α i).1.val % 2 = 0).card =
      (Finset.univ.filter fun i => (α i).1.val % 2 = 1).card at hbal
    simp only [scale]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcomplement, ← hbal,
      ← mul_pow, inv_mul_cancel₀ hu, one_pow]
  rw [ExteriorAlgebra.map_apply_ιMulti]
  change ExteriorAlgebra.ιMulti ℂ n (fun i => f (ψ i)) = _
  rw [funext hψ, AlternatingMap.map_smul_univ, hprod, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Apply the terminal response to balanced site rows of the actual marked
history. The Fourier field bound uses every mode in the terminal inclusion,
including the discarded modes that contract. The momentum envelope
`L * s` pays each jet derivative in the weighted row mass. At the
moving stop the inclusion is supplied by `terminalGridEmbedding`
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessMovingInsertion_lastMode_of_stoppedSiteRows
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (b : ℕ) (B H lo hi L κ : ℝ) (hB : 0 ≤ B) (hlo : 0 < lo)
    (hhi : 0 ≤ hi) (hL : 0 < L) (hκ : 0 ≤ κ) :
    ∃ η Drows : ℝ, 0 < η ∧ 0 ≤ Drows ∧
      ∀ (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
        (w₀ : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
        (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) {m₀ : ℕ}
        (h : Fintype.card (FirstStepConvolutionSlow
          (witnessMovingModeCutoff T y (sourceFastSetup F z))) = m₀ + 2)
        (frame : GeneratorSpace (m₀ + 2) ≃ₗ[ℂ] GeneratorSpace (m₀ + 2))
        (Q : WitnessMovingRetainedAlgebra T y F z),
      ∀ (s q C₀ C₁ : ℝ), rgTorusShapeNorm T ≤ H →
        lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi → 0 ≤ q → 0 ≤ C₁ →
      ∀ {d m : ℕ}, m ≤ b → ∀ (e : Fin (m + 2) ↪ Fin d)
        (v : Fin d → ℂ) (active : Finset (Fin d))
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin m → ℂ) (Y : Algebra d),
        let c : ℂ := Real.sqrt (T.scale : ℝ)
        (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
        (∀ i, i ∉ active → v i = 0) →
        (∀ i, ‖g i‖ ≤ B) →
        (∀ i, c ^ 2 * g i = v (e (Fin.castAdd 2 i))) →
        (∀ i : Fin 2, e (Fin.natAdd m i) ∈ active) →
        IsNilpotent Y →
      ∀ (bareCov : Matrix (Fin d) (Fin d) ℂ)
        (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
        (f : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
        (A : ℕ → Algebra d) (X Qgrid : Algebra d) (J : ℕ) (vacuum : ℂ),
      GrassmannEven X → GrassmannEven Qgrid →
      let bare := finiteVolumeShellMoment bareCov LinearMap.id LinearMap.id
      let Z₀ := bare X
      let Q₀ := Ring.inverse Z₀ * bare (X * Qgrid)
      let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f A Z₀
      let unmarked := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A Z₀ J
      let marked t := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A
        (bare (X * (1 + t • Qgrid))) J
      let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f A Z₀ Q₀
      let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
      let read := ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp
        (lastModeGridRestriction e))
      let increment j := grassmannScalarPart d (witnessEndpointGaussianStep (C j)
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j)))
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
          (Z j * IsNilpotent.exp (A j))) (R j))
      IsUnit Z₀ →
      (∀ j ≤ J, GrassmannEven (Z j)) →
      (∀ j < J, IsNilpotent (A j) ∧ GrassmannEven (A j) ∧
        IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (Z j * IsNilpotent.exp (A j)))) →
      E unmarked = Complex.exp vacuum • E (IsNilpotent.exp Y) →
      ‖read Y‖ < η → ‖grassmannScalarPart d Q₀‖ ≤ C₀ * q →
      (∀ j < J, ‖increment j‖ ≤ C₁ * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) →
      ∀ (I : Fin (m + 2) → Type) [∀ k, Fintype (I k)]
        (K : ∀ k, I k → ℂ) (α : ∀ k, I k → Fin (2 * (k.val + 1)) → JetLeg)
        (x : ∀ k, I k → Fin (2 * (k.val + 1)) → Q[torusFirstStepModePeriodLattice T]),
      let Γ := torusFirstStepModePeriodLattice T
      let ψ k i j := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
        (α k i j).1 (α k i j).2 (x k i j)
      let restrict := ExteriorAlgebra.map (lastModeGridRestriction e)
      restrict (E (R J)) = restrict
        (∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (ψ k i)) →
      (∀ k i, InfraredBalancedLabels (fun j => (α k i j).1)) →
      (∀ l a, |jetMomentumCoordinate (finiteVolumeBBFGridMomentum Γ τ (grid (e l))) a|
        ≤ L * s) →
      (∀ k, (∑ i, ‖K k i‖ * (L * s) ^ jetWordOrder (α k i)) ≤
        q * s ^ (κ - ((k.val : ℝ) + 1))) →
      ∀ (factor vacuumScalar : ℂ) (V : Algebra 2), IsNilpotent V →
      ∀ (k : Fin 2 → ℂ),
      let kinetic := bilinearForm 2 (Matrix.diagonal k)
      let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
        (c • lastModeGridRestriction (e ∘ Fin.natAdd m))
      let X₀ := witnessMovingIntegration T y F z
        (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w₀ y (fun _ => 0)))
      let stop := lastModeMovingStoppedPolynomial T y F z h frame
      (∀ t : ℂ, stop (X₀ * (1 + t • Q)) =
        factor • (terminal (marked t) * IsNilpotent.exp kinetic)) →
      terminal (IsNilpotent.exp Y) = vacuumScalar • NormedSpace.exp V →
      let P := grassmannScalarPart 2 (stop X₀)
      let H := V + kinetic
      P = (factor * Complex.exp vacuum) * vacuumScalar ∧
      stop X₀ = P • NormedSpace.exp H ∧
      ∃ a : ℂ, ∃ W : Algebra 2,
        witnessMovingUnnormalizedInsertion D β ξ T hT w₀ y F z Q =
          P * berezin 2 (NormedSpace.exp H * (algebraMap ℂ (Algebra 2) a + W)) ∧
        ‖a‖ ≤ (C₀ + C₁ * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ + Drows) * q ∧
        witnessLastModeAlgebraMass W ≤ Drows * q * (T.scale : ℝ) ^ (-κ) ∧
        ∀ U : Finset (Fin 4), (monomialBasis 2).coord U W ≠ 0 → U.card = 2 ∨ U.card = 4 := by
  obtain ⟨η, Drows, hη, hDrows, hlast⟩ :=
    witnessMovingInsertion_lastMode_of_stoppedRows D b B H lo hi (b + 2 : ℕ) κ
      hB hlo hhi (by positivity) hκ
  refine ⟨η, Drows, hη, hDrows, ?_⟩
  intro β ξ T hT w₀ y F z m₀ h frame Q s q C₀ C₁ hshape hlow hhigh hq hC₁
    d m hm e v active grid τ g Y c hv hva hg hgscale hsel hY bareCov C f A X Qgrid J vacuum
    hX hQ bare Z₀ Q₀ Z unmarked marked R E read increment hbare hZ hA hchart hsmall hinitial hincrement
    I _ K α x Γ ψ restrict hrows hbal hjet hmass
  let r := Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)
  let V : ℂ := Fintype.card Q[Γ]
  let G : GeneratorSpace d →ₗ[ℂ] GeneratorSpace (m + 2) :=
    firstStepGaussianLinearGeneratorMap
      (fun j i => if e i = j then V * (r : ℂ) else 0)
      (fun j i => if e i = j then (r : ℂ) else 0)
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hs : 0 < s := pos_of_mul_pos_right (hlo.trans_le hlow) hN.le
  let weight k i j := (L * s) ^ (α k i j).2.order
  have hpos k i j : 0 < weight k i j := pow_pos (mul_pos hL hs) _
  let K' k i := ((∏ j, (weight k i j : ℂ))) * K k i
  let field k i j := (weight k i j : ℂ)⁻¹ • G (ψ k i j)
  have hrepr : read (E (R J)) = ∑ k, ∑ i, K' k i •
      ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (field k i) := by
    dsimp only [read, restrict] at hrows ⊢
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hrows,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [terminalSiteWord_eq T Γ (witnessLastMode_card_modeQuotient T) grid e τ
      (α k i) (x k i) (hbal k i)]
    have hfield (j : Fin (2 * (k.val + 1))) :
        G (ψ k i j) = (weight k i j : ℂ) • field k i j := by
      simp only [field, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos k i j).ne'),
        one_smul]
    rw [funext hfield, AlternatingMap.map_smul_univ, smul_smul]
    dsimp only [K']
    rw [mul_comm (K k i)]
  have hfields k i j : (∑ a, ‖field k i j a‖) ≤ (b + 2 : ℕ) * r := by
    have hcap (l : Fin (m + 2)) :
        ‖jetLegMultiplier (α k i j).1 (α k i j).2
          (finiteVolumeBBFGridMomentum Γ τ (grid (e l)))‖ ≤ weight k i j :=
      jetLegMultiplier_norm_le_of_coordinates _ _ _ _ (hjet l)
    have hmassField := terminalSiteField_mass Γ grid e τ (α k i j).1 (α k i j).2 (x k i j)
      r (weight k i j) (Real.sqrt_nonneg _) (hpos k i j).le hcap
    simp only [field, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hpos k i j), ← Finset.mul_sum]
    calc
      _ ≤ (weight k i j)⁻¹ * ((↑(m + 2) : ℝ) * weight k i j * r) :=
        mul_le_mul_of_nonneg_left hmassField (by positivity)
      _ = (m + 2 : ℕ) * r := by field_simp [(hpos k i j).ne']
      _ ≤ _ := by gcongr
  have hmass' (k : Fin (m + 2)) : (∑ i, ‖K' k i‖) ≤ q * s ^ (κ - ((k.val : ℝ) + 1)) := by
    have hweight (i : I k) : ‖K' k i‖ = ‖K k i‖ * (L * s) ^ jetWordOrder (α k i) := by
      simp only [K', norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hpos k i _)]
      rw [mul_comm, jetWordOrder]
      simp only [weight, Finset.prod_pow_eq_pow_sum]
    simp only [hweight]
    exact hmass k
  exact hlast β ξ T hT w₀ y F z h frame Q s q C₀ C₁ hshape hlow hhigh hq hC₁
    hm e v active c g Y hv hva hg hgscale hsel hY bareCov C f A X Qgrid J vacuum hX hQ
    hbare hZ hA hchart hsmall hinitial hincrement I K' field hrepr hfields hmass'

end TiltedIsing.Impl.Transfer
