-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeMomentum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import TiltedIsing.Impl.Lozenge.GeometryTorusCutCoordinates
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-! # The volume in the last-mode Fourier normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

private def witnessLastMode_periodVector (B : RGPeriodBasis) (m n : ℤ) : HexCoord :=
  (m * B.a + n * B.b, m * B.c + n * B.d)

private theorem witnessLastMode_periodCoordinates (B : RGPeriodBasis) (m n : ℤ) :
    torusCutCoordinates B (realHex (witnessLastMode_periodVector B m n)) = ((m : ℝ), (n : ℝ)) := by
  apply Prod.ext
  · dsimp [torusCutCoordinates, realHex, witnessLastMode_periodVector]
    push_cast
    linear_combination (m : ℝ) * B.right₁₁ + (n : ℝ) * B.right₁₂
  · dsimp [torusCutCoordinates, realHex, witnessLastMode_periodVector]
    push_cast
    linear_combination (m : ℝ) * B.right₂₁ + (n : ℝ) * B.right₂₂

private def witnessLastMode_integerPeriodMap (B : RGPeriodBasis) :
    HexCoord →+ rgPeriodLattice B where
  toFun x := ⟨witnessLastMode_periodVector B x.1 x.2, by
    have h₀ : (B.a, B.c) ∈ rgPeriodLattice B := AddSubgroup.subset_closure ⟨0, rfl⟩
    have h₁ : (B.b, B.d) ∈ rgPeriodLattice B := AddSubgroup.subset_closure ⟨1, rfl⟩
    rw [show witnessLastMode_periodVector B x.1 x.2 =
        x.1 • (B.a, B.c) + x.2 • (B.b, B.d) from rfl]
    exact (rgPeriodLattice B).add_mem ((rgPeriodLattice B).zsmul_mem h₀ x.1)
      ((rgPeriodLattice B).zsmul_mem h₁ x.2)⟩
  map_zero' := Subtype.ext (by simp [witnessLastMode_periodVector])
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext <;> simp [witnessLastMode_periodVector, add_mul] <;> ring

/-- The quotient of positions has exactly the source volume. In
particular this computation holds before passing to a sequence of
tori, including at the stage where one normalizes the Fourier rows
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessLastMode_card_siteQuotient (T : RGTorusShape) :
    Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = rgTorusVolume T := by
  let B := T.basis
  let f := witnessLastMode_integerPeriodMap B
  have hfi : Function.Injective f := by
    intro x y h
    have hxy := congrArg (fun v : rgPeriodLattice B => torusCutCoordinates B (realHex v.val)) h
    change torusCutCoordinates B (realHex (witnessLastMode_periodVector B x.1 x.2)) =
      torusCutCoordinates B (realHex (witnessLastMode_periodVector B y.1 y.2)) at hxy
    rw [witnessLastMode_periodCoordinates, witnessLastMode_periodCoordinates] at hxy
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst hxy))
      (Int.cast_injective (congrArg Prod.snd hxy))
  have hfs : Function.Surjective f := by
    intro x
    let g := (rgPeriodLattice B).subtype.comp f
    have hle : rgPeriodLattice B ≤ g.range := by
      rw [rgPeriodLattice]
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨(1,0), by change witnessLastMode_periodVector B 1 0 = _; simp [witnessLastMode_periodVector]⟩
      · exact ⟨(0,1), by change witnessLastMode_periodVector B 0 1 = _; simp [witnessLastMode_periodVector]⟩
    obtain ⟨v, hv⟩ := hle x.property
    exact ⟨v, Subtype.ext hv⟩
  let e := AddEquiv.ofBijective f ⟨hfi, hfs⟩
  let b := (Module.Basis.finTwoProd ℤ).map e.toIntLinearEquiv
  have hcol (j : Fin 2) : (b j).val =
      witnessLastMode_periodVector B (Module.Basis.finTwoProd ℤ j).1 (Module.Basis.finTwoProd ℤ j).2 := by
    rw [show b = (Module.Basis.finTwoProd ℤ).map e.toIntLinearEquiv from rfl,
      Module.Basis.map_apply]
    rfl
  have h := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ) (rgPeriodLattice B) b
  rw [AddSubgroup.index_eq_card, Module.Basis.det_apply, Matrix.det_fin_two] at h
  change Nat.card (HexCoord ⧸ rgPeriodLattice B) =
    ((b 0).val.1 * (b 1).val.2 - (b 1).val.1 * (b 0).val.2).natAbs at h
  rw [hcol, hcol, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one] at h
  simpa only [Nat.card_eq_fintype_card, witnessLastMode_periodVector, one_mul, zero_mul,
    zero_add, add_zero, rgTorusVolume, rgPeriodBasisVolume, B] using h

/-- The coordinate reflection used by the actual Fourier table
keeps the number of modes per colour equal to the same volume. -/
theorem witnessLastMode_card_modeQuotient (T : RGTorusShape) :
    Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) = rgTorusVolume T := by
  rw [← Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv]
  exact witnessLastMode_card_siteQuotient T

private theorem witnessLastMode_circle_eq_of_exp {r s : ℝ} (h : Circle.exp r = Circle.exp s) :
    (r : AddCircle (2 * Real.pi)) = (s : AddCircle (2 * Real.pi)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  exact ⟨m, by rw [hm, zsmul_eq_mul]; ring⟩

/-- Every point of the physical shifted grid is realized by an
actual quotient Fourier character. This applies to any chosen
nearest mode, also when two grid points tie or the selected mode is
a zero of the dispersion (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_exists_actualCharacter (T : RGTorusShape)
    (y : Fin 3 → ℂ) (q : FourierTorus)
    (hq : q ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)) :
    ∃ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      let k := torusFirstStepActualModeMomentum y η
      ((k.1 : AddCircle (2 * Real.pi)), (k.2 : AddCircle (2 * Real.pi))) = q := by
  classical
  let B := rgKasteleynModeBasis T.basis
  let θ := rgKasteleynModeShift T y
  let Γ := torusFirstStepModePeriodLattice T
  let τ := torusFirstStepOrientationCharacter y
  obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hq
  let t₁ := 2 * Real.pi * m.1 + θ.1
  let t₂ := 2 * Real.pi * m.2 + θ.2
  let k := (B.i₁₁ * t₁ + B.i₂₁ * t₂, B.i₁₂ * t₁ + B.i₂₂ * t₂)
  let A := finiteVolumeJetChargeCharacter (jetBlackLabel 0) k
  have hA (v : HexCoord) : A v = (Circle.exp (momentumPairing k (v.1,v.2)) : ℂ) := by
    simp only [A, finiteVolumeJetChargeCharacter, AddChar.coe_mk, jetLabelSign,
      jetBlackLabel, Fin.val_zero, mul_zero, Nat.zero_mod, ite_true, one_mul,
      rgIntegerDisplacement, Circle.coe_exp, mul_comm Complex.I]
  have h₁ : momentumPairing k (B.a, B.c) = t₁ := by
    dsimp only [k, momentumPairing]
    linear_combination t₁ * B.right₁₁ + t₂ * B.right₂₁
  have h₂ : momentumPairing k (B.b, B.d) = t₂ := by
    dsimp only [k, momentumPairing]
    linear_combination t₁ * B.right₁₂ + t₂ * B.right₂₂
  let R := τ / A
  have htrivial : Γ ≤ R.toAddMonoidHom.ker := by
    change torusFirstStepModePeriodLattice T ≤ _
    rw [← rgKasteleynModeBasis_lattice T, rgPeriodLattice]
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    have hroot (v : HexCoord) (l : ℤ)
        (h : momentumPairing k (v.1,v.2) =
          2 * Real.pi * l + torusFirstStepOrientationAngle y v) :
        v ∈ R.toAddMonoidHom.ker := by
      have he : Circle.exp (momentumPairing k (v.1,v.2)) =
          Circle.exp (torusFirstStepOrientationAngle y v) :=
        Circle.exp_eq_exp.mpr ⟨l, by rw [h]; ring⟩
      have hτ : τ v = (Circle.exp (torusFirstStepOrientationAngle y v) : ℂ) := by
        change Complex.exp (Complex.I * _) = _
        rw [Circle.coe_exp, mul_comm]
      change (τ / A) v = 1
      rw [AddChar.div_apply', hτ, hA, he, div_self (Circle.coe_ne_zero _)]
    fin_cases i
    · exact hroot (B.a,B.c) m.1 h₁
    · exact hroot (B.b,B.d) m.2 h₂
  let η := AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift Γ R.toAddMonoidHom htrivial)
  have hη (x : HexCoord) : η (x : HexCoord ⧸ Γ) = R x := rfl
  have hshift : infraredShiftedCharacter Γ τ η = A := by
    ext v
    rw [infraredShiftedCharacter, AddChar.div_apply', AddChar.compAddMonoidHom_apply,
      QuotientAddGroup.mk'_apply, hη]
    change τ v / (τ / A) v = A v
    rw [AddChar.div_apply', div_div_eq_mul_div, mul_comm,
      mul_div_cancel_right₀ _ (τ.val_isUnit v).ne_zero]
  have hunit (v : HexCoord) : ‖A v‖ = 1 := by rw [hA]; exact Circle.norm_coe _
  refine ⟨η, ?_⟩
  let k' := torusFirstStepActualModeMomentum y η
  have hk' : k' = -infraredCharacterMomentum A := by
    change -infraredCharacterMomentum (infraredShiftedCharacter Γ τ η) = _
    rw [hshift]
  have h (v : HexCoord) :
      Circle.exp (momentumPairing k' (v.1,v.2)) = Circle.exp (momentumPairing k (v.1,v.2)) := by
    apply Subtype.ext
    rw [← hA, infraredCharacterMomentum_apply A hunit v, Circle.coe_exp, hk']
    congr 1
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_add, Complex.ofReal_neg]
    ring
  have hl := witnessLastMode_circle_eq_of_exp (h (1,0))
  have hr := witnessLastMode_circle_eq_of_exp (h (0,1))
  simp only [momentumPairing, Int.cast_zero, Int.cast_one, mul_one, mul_zero, add_zero,
    zero_add] at hl hr
  exact (Prod.ext hl hr).trans hm

/-- The physical mode and its flavour-shifted shell mode label
the same point of the reciprocal grid. The inverse characters here
come from using the signed Kasteleyn momentum convention for the
physical mode (§5.5.2 [`sec:finite-volume-sources`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessLastMode_flavourMomentum_eq_actual (T : RGTorusShape)
    (y : Fin 3 → ℂ) (p : Fin 2 → ℝ × ℝ) (w : Fin 2)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let shift := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ) (w, η⁻¹)
    let proj := fun k : ℝ × ℝ =>
      ((k.1 : AddCircle (2 * Real.pi)), (k.2 : AddCircle (2 * Real.pi)))
    proj (p w + shift) = proj (torusFirstStepActualModeMomentum y η) := by
  intro Γ θ shift proj
  let τ := torusFirstStepOrientationCharacter y
  let α := infraredShiftedCharacter Γ τ η
  have hθ (v : HexCoord) : ‖θ v‖ = 1 := by
    change ‖τ⁻¹ v‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hα (v : HexCoord) : ‖α v‖ = 1 := by
    simp only [α, τ, infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
      norm_mul, torusFirstStepOrientationCharacter_norm, η.norm_apply, mul_one]
  let k := torusFirstStepActualModeMomentum y η
  have hphys (v : HexCoord) :
      Circle.exp (momentumPairing (p w + shift) (v.1,v.2)) =
        Circle.exp (momentumPairing k (v.1,v.2)) := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    have hleft := finiteVolumeBBFGrid_physical_planeWave Γ p θ hθ w η⁻¹ v
    change Complex.exp (Complex.I * (momentumPairing (p w + shift) (v.1,v.2) : ℂ)) =
      (θ v)⁻¹ * η⁻¹ (v : HexCoord ⧸ Γ) at hleft
    rw [mul_comm _ Complex.I, hleft]
    simp only [θ, AddChar.inv_apply', inv_inv]
    have hvalue : α v = τ v * (η (v : HexCoord ⧸ Γ))⁻¹ := by
      change (τ / η.compAddMonoidHom (QuotientAddGroup.mk' Γ)) v = _
      rw [AddChar.div_apply', AddChar.compAddMonoidHom_apply, QuotientAddGroup.mk'_apply,
        div_eq_mul_inv]
    rw [← hvalue, infraredCharacterMomentum_apply α hα]
    change _ = Complex.exp ((momentumPairing (-infraredCharacterMomentum α) (v.1,v.2) : ℂ) * Complex.I)
    congr 1
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_add, Complex.ofReal_neg]
    ring
  have hl := witnessLastMode_circle_eq_of_exp (hphys (1,0))
  have hr := witnessLastMode_circle_eq_of_exp (hphys (0,1))
  apply Prod.ext
  · simpa [momentumPairing, proj, k] using hl
  · simpa [momentumPairing, proj, k] using hr

end TiltedIsing.Impl.Transfer
