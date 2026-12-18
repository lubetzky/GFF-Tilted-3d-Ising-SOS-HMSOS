-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityUnitPrepared
public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
public import TiltedIsing.Impl.RG.JetKernelLocalReadout
public import TiltedIsing.Impl.Reference.PlaneBirthTrack
import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts
import all TiltedIsing.Impl.RG.RouteBReferenceMarkedReceivingContacts
import all TiltedIsing.Impl.Reference.W4PositiveNativeProbeUnits
import TiltedIsing.Impl.RG.JetKernelOnsiteSymbol
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

private theorem shortLag_unitQuadratic_symbol (D : AdaptedInfraredCutoffData) (i : Fin 2)
    (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) :
    (jetLocalQuadratic D.shell.p i JetMultiIndex.zero 1).symbol 1 β p =
      jetWordDelta (jetQuadraticWord i JetMultiIndex.zero) (fun k => (β k, JetMultiIndex.zero)) := by
  classical
  rw [(jetLocalQuadratic_isOnsite _ _ _ _).symbol_eq]
  simp only [jetLocalQuadratic, JetKernel.onsite_value, forall_const, ite_true, one_mul]
  rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · simp [jetWordMultiplier]
  · intro m _ hm
    have hz : jetWordDelta (jetQuadraticWord i JetMultiIndex.zero) (fun k => (β k, m k)) = 0 := by
      by_contra hn
      obtain ⟨π, hπ⟩ := jetWordDelta_nonzero _ _ hn
      apply hm
      funext l
      have h := congrArg Prod.snd (congrFun hπ (π.symm l))
      have hj (k : Fin 2) : (jetQuadraticWord i JetMultiIndex.zero k).2 = JetMultiIndex.zero := by
        fin_cases k <;> rfl
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.trans (hj _)
    rw [hz, zero_mul]
  · simp

private theorem shortLag_unitBirth_planeAtom_term (D : AdaptedInfraredCutoffData)
    (i : Fin 2) (a : ℂ) (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) :
    let K := nativePositionLocalWordLabels
    let χ := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D i) = 1)
    planeLabelTerm D (K.degree 1) (K.colors 1) (K.directions 1)
      (markedPush (K.degree 1) (nativePositionContactAtoms K (fun _ _ => a) 1)) 2
      (nativePositionLocalPairColors χ) β p =
      -a * jetWordDelta (jetQuadraticWord i JetMultiIndex.zero) (fun k => (β k, JetMultiIndex.zero)) := by
  classical
  intro K χ
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, σ} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({σ} : Finset _) := by decide
  have hColors : nativePositionLocalPairColors χ =
      fun k => planeColourOfLabel D (jetQuadraticLabels i (σ k)) := by
    funext k
    fin_cases k <;> simp [χ, σ, jetQuadraticLabels, nativePositionLocalPairColors,
      planeColourOfLabel_black, planeColourOfLabel_white]
  dsimp only [K]
  rw [markedContact_planeTerm_two D (fun _ _ => a)
    (show NativePositionLocalLabel 1 from nativePositionLocalPairColors χ) β p]
  simp only [hperm, Finset.sum_insert hne, Finset.sum_singleton, hColors,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
  simp only [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_one_mul]
  simp only [funext_iff, Fin.forall_fin_two, (planeColourOfLabel_injective D).eq_iff,
    Equiv.swap_apply_left, Equiv.swap_apply_right, jetQuadraticLabels, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [jetWordDelta]
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    fun u v => if (β u, JetMultiIndex.zero) = jetQuadraticWord i JetMultiIndex.zero v then 1 else 0
  change _ = -a * M.det
  rw [Matrix.det_fin_two M]
  dsimp only [M]
  simp only [jetQuadraticWord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Prod.mk.injEq, and_true]
  have hDistinct : jetBlackLabel i ≠ jetWhiteLabel i := by
    fin_cases i <;> decide
  by_cases hb₀ : β 0 = jetBlackLabel i <;> by_cases hw₀ : β 0 = jetWhiteLabel i <;>
    by_cases hb₁ : β 1 = jetBlackLabel i <;> by_cases hw₁ : β 1 = jetWhiteLabel i <;>
    simp [hb₀, hw₀, hb₁, hw₁, hDistinct, Ne.symm hDistinct]

/-- The normalized plane birth atom represents the full zero-transfer
sampled quadratic at every conserving test and field degree. -/
theorem shortLag_unitBirth_planeLeafSymbolInv
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (i : Fin 2)
    (hdiv : nativeDivisor D g j ≠ 0)
    {I : Fin 2 → Type*} (ord : NativePositionWordLabels I)
    (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let χ := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D i) = 1)
    let L := nativeSeedLabels ord χ
    let U := nativeSeedWords ord χ U₀ (nativeSourceUnitAtomAmplitude D g j)
    PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
      (fun l => (-(nativeDivisor D g j)⁻¹) • markedPush (L.degree 1) (U 1) l) j
      (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
      (jetLocalQuadratic D.shell.p i JetMultiIndex.zero 1) := by
  classical
  intro χ L U n β p _ _
  let : Unique (nativeSeedIndex (I 0) 1) := inferInstanceAs (Unique PUnit)
  let : Fintype (nativeSeedIndex (I 0) 1) := inferInstanceAs (Fintype PUnit)
  let l : nativeSeedIndex (I 0) 1 := PUnit.unit
  let f (l : nativeSeedIndex (I 0) 1) :=
    (packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
      planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1)
        (fun l => (-(nativeDivisor D g j)⁻¹) • markedPush (L.degree 1) (U 1) l) (n+2) l β p
  change HasSum f _
  suffices h : (∑ l, f l) =
      (jetLocalQuadratic D.shell.p i JetMultiIndex.zero 1).symbol (n+1) β p by
    rw [← h]
    exact hasSum_fintype f
  rw [Fintype.sum_unique]
  change _ * planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1)
    (fun l => (-(nativeDivisor D g j)⁻¹) • markedPush (L.degree 1) (U 1) l) (n+2) l β p = _
  by_cases hn : n = 0
  · subst n
    have hFinite : IsFiniteMeasure (markedPush (L.degree 1) (U 1) l).variation :=
      complexMeasure_isFiniteMeasure_variation _
    rw [planeLabelTerm_smul_label]
    have hAtom :
        planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1)
          (markedPush (L.degree 1) (U 1)) 2 l β p =
        planeLabelTerm D (nativePositionLocalWordLabels.degree 1)
          (nativePositionLocalWordLabels.colors 1) (nativePositionLocalWordLabels.directions 1)
          (markedPush (nativePositionLocalWordLabels.degree 1)
            (nativePositionContactAtoms nativePositionLocalWordLabels
              (fun _ _ => nativeSourceUnitAtomAmplitude D g j) 1)) 2
          (nativePositionLocalPairColors χ) β p := rfl
    rw [hAtom, shortLag_unitBirth_planeAtom_term, shortLag_unitQuadratic_symbol]
    let z := jetWordDelta (jetQuadraticWord i JetMultiIndex.zero) (fun k => (β k, JetMultiIndex.zero))
    calc
      _ = ((nativeSourceUnitAtomAmplitude D g j * (packet7C3SeedPhysicalFactor D 2 : ℂ)) *
            (nativeDivisor D g j)⁻¹) * z := by unfold z; ring
      _ = z := by rw [nativeSourceUnitAtomAmplitude_mul_seedPhysicalFactor, mul_inv_cancel₀ hdiv, one_mul]
  · rw [planeLabelTerm_of_deg_ne _ _ _ _ _ _ _ _ _ (by change 2 ≠ n + 2; omega), mul_zero]
    symm
    exact JetKernel.onsite_symbol_of_degree_ne _ _ _ _ _ _ _ _ _ (by omega) _ _

/-- In lattice field order the incoming marked carry of the actual birth
track has the symbol of the sampled diagonal unit. -/
theorem shortLag_unitBirth_receivingCarryInv
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (i : Fin 2)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hdiv : nativeDivisor D g j ≠ 0) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let L := (nativePositionPlaneBirthLabels (decide (w = 1)) j 0).2
    let U := nativePositionPlaneBirthTrack D g w j seed 0
    let V : NativePositionWords L := fun m l => if m = 0 then U m l else -U m l
    let deg := nativePositionMarkedUntrimmedDegree L
    PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
      (fun l => markedPush deg (nativePositionMarkedUntrimmedRows L D g j V) (.inl l)) j
      (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
      (jetLocalQuadratic D.shell.p i JetMultiIndex.zero 1) := by
  intro w L U V deg
  let ord := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2
  let U₀ := nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 seed j 0
  have hInv := shortLag_unitBirth_planeLeafSymbolInv D g j i hdiv ord U₀
  have hMark (l : (nativePositionPlaneBirthLabels (decide (w = 1)) j 0).1 1) :
      markedPush deg (nativePositionMarkedUntrimmedRows L D g j V) (.inl l) =
        (-(nativeDivisor D g j)⁻¹) • markedPush (L.degree 1) (U 1) l := by
    change (((nativeDivisor D g j)⁻¹ ^ (2/2 : ℕ)) •
        (if (1 : Fin 2) = 0 then U 1 l else -U 1 l)).map (fermionRestrict 2 1) = _
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, Nat.reduceDiv, pow_one,
      smul_neg, ← neg_smul, markedPush]
    exact VectorMeasure.map_smul _
  rw [show (fun l => markedPush deg (nativePositionMarkedUntrimmedRows L D g j V) (.inl l)) =
    fun l => (-(nativeDivisor D g j)⁻¹) • markedPush (L.degree 1) (U 1) l from funext hMark]
  exact hInv

end TiltedIsing.Impl.Reference.Packet7R1
