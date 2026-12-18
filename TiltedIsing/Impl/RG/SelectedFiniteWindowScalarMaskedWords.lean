-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarTransferWords
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCumulantRows
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTwoSourceLogOrder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarLogSum
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarProfileWick
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries

/-! # Signed scalar tuple regrouping from the actual masked vertices -/

public section

open MeasureTheory
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- At one vertex of an ordered allocation, test the actual source
slots in their inherited order. Each source test includes the
single-mode normalization used by the scalar spatial fibre. -/
@[expose] noncomputable def selectedScalarAllocatedTransferWord
    (w : Window) (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ℤ × ℤ)
    {k : ℕ} (allocate : Fin 2 → Fin k) (i : Fin k) (v : SelectedScalarInputWord) :
    Alg (irDim (packet7InitialRadius w.D) w.L) :=
  let m := Fintype.card {l : Fin 2 // allocate l = i}
  let labels := Fintype.orderIsoFinOfCardEq {l : Fin 2 // allocate l = i} (rfl :
    Fintype.card {l : Fin 2 // allocate l = i} = m)
  let tr (l : Fin m) := if (labels l).val = 0 then q else -q
  ((w.L : ℂ)⁻¹ ^ m) •
    finiteWindowTransferWord w (fun l => (v.2 l).1) (fun l => selectedPlaneDirections (v.2 l))
      tr (U v.1.val m v.2 (fun l => col (labels l).val))

private theorem selectedScalarTuple_shapeRead_allocatedWords
    (w : Window) (g : ℝ) (j r : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ℤ × ℤ)
    (p : SelectedP180ScalarTuple r) :
    let C := (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j (zAt w g j)
    finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) p).val U col q =
      (((r+1).factorial : ℂ)⁻¹) * scalarPart (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (selectedScalarAllocatedTransferWord w U col q p.allocate i
            ⟨⟨p.fields i,p.fields_even i,p.fields_positive i⟩,p.legs i⟩))))) := by
  intro C
  rw [finiteWindowScalarModeShapeRead_eq_transferWords]
  rcases p with ⟨fields, he, hp, legs, allocate, hb⟩
  simp only [selectedP180ScalarTupleEquiv, selectedPlaneOccurrenceFactor,
    selectedP180ScalarShapeOfWords, Nat.factorial_zero, Nat.cast_one, mul_one]
  rfl

private def scalarAllocatedBalanced {k : ℕ} (p : Fin k → SelectedScalarInputWord) : Prop :=
    let f (i : Fin k) := (p i).1.val
    let η := jetKernelOneStepInputEnum f
    let black (h : Fin (Fintype.card (Σ i, Fin (f i)))) : Prop :=
      ((p (η.symm h).1).2 (η.symm h).2).1.2 = true
    Fintype.card {h // ¬ black h} = Fintype.card {h // black h}

private theorem scalarAllocatedCumulant_eq_zero
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ℤ × ℤ)
    (hV : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation)
    {r : ℕ} (alloc : Fin 2 → Fin (r+1)) (p : Fin (r+1) → SelectedScalarInputWord)
    (hn : ¬ scalarAllocatedBalanced p) :
    ((r+1).factorial : ℂ)⁻¹ * scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant
        (Matrix.diagonal ((packet7C3Parameters w.D).shellCovariance
          (packet7InitialRadius w.D) w.L j (zAt w g j)))
        (fun i => splitAlg (substitute (selectedScalarAllocatedTransferWord w U col q alloc i (p i)))))) =
      0 := by
  classical
  let k := r+1
  let f (i : Fin k) := (p i).1.val
  let β (i : Fin k) (l : Fin (f i)) := ((p i).2 l).1
  let dirs (i : Fin k) (l : Fin (f i)) := selectedPlaneDirections ((p i).2 l)
  let src (i : Fin k) := Fintype.card {l : Fin 2 // alloc l = i}
  let labels (i : Fin k) := Fintype.orderIsoFinOfCardEq {l : Fin 2 // alloc l = i} (rfl :
    Fintype.card {l : Fin 2 // alloc l = i} = src i)
  let UV (i : Fin k) := U (f i) (src i) (p i).2 (fun l => col ((labels i) l).val)
  let tr (i : Fin k) (l : Fin (src i)) := if ((labels i) l).val = 0 then q else -q
  let T := packet7InitialRadius w.D/2*w.L
  let G (i : Fin k) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (tr i l))⁻¹
  have hG (i : Fin k) : Measurable (G i) := by
    apply Finset.measurable_prod
    intro l _
    simp_rw [finiteWindowTransferCharacter_inv_eq_fourier]
    unfold dot
    fun_prop
  have hB (i : Fin k) (y) : ‖G i y‖ ≤ 1 := by
    simp only [G, norm_prod, finiteWindowTransferCharacter_inv_eq_fourier,
      Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one, le_refl]
  let R := referenceUV_torusPlacedRole β (fun _ _ => (none : Option (Fin 0)))
  have hR : firstTreeRoleCount R .fastWhite ≠ firstTreeRoleCount R .fastBlack := by
    apply mt _ hn
    have hBlack (h : Fin (Fintype.card (Σ i, Fin (f i)))) :
        (R h = .fastBlack) ↔
          (β ((jetKernelOneStepInputEnum f).symm h).1
            ((jetKernelOneStepInputEnum f).symm h).2).2 = true := by
      simp [R, referenceUV_torusPlacedRole]
    have hWhite (h : Fin (Fintype.card (Σ i, Fin (f i)))) :
        (R h = .fastWhite) ↔
          ¬ (β ((jetKernelOneStepInputEnum f).symm h).1
            ((jetKernelOneStepInputEnum f).symm h).2).2 = true := by
      cases he : (β ((jetKernelOneStepInputEnum f).symm h).1
        ((jetKernelOneStepInputEnum f).symm h).2).2 <;> simp [R, referenceUV_torusPlacedRole, he]
    intro hh
    exact (Fintype.card_congr (Equiv.subtypeEquivRight hWhite)).symm.trans
      (hh.trans (Fintype.card_congr (Equiv.subtypeEquivRight hBlack)))
  let _ (i : Fin k) : IsFiniteMeasure (UV i).variation :=
    hV _ _ _ _ (p i).1.property.1 (p i).1.property.2
      (by simpa [src] using Fintype.card_le_of_injective _ (Subtype.val_injective :
        Function.Injective (Subtype.val : {l : Fin 2 // alloc l = i} → Fin 2)))
  have hUnbalanced := packet8_finiteWindow_profileScalarCumulant_eq_zero_of_unbalanced
    w g j (r := r) (f := f) (m := src) β dirs UV G hG (fun _ => 1) hB hR
  let c := packet7InitialRadius w.D
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let F := centeredCumulantTest (Matrix.diagonal ((packet7C3Parameters w.D).shellCovariance
      c w.L j (zAt w g j))) (n := k) scalarPart
  let V' i := finiteWindowTransferWord w (β i) (dirs i) (tr i) (UV i)
  let V i : Alg (irDim c w.L) := ∑ u : Finset (Fin (4*irDim c w.L)),
    (∫ᵛ y, G i y * (basis _).coord u (ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => nativeOrdinaryOccurrenceJet c w.L T a (β i l) ((dirs i l).map E)
        (y (.inl l)))) ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (UV i)]) • basis _ u
  have hV_eq (i : Fin k) : V' i = V i := by
    unfold V' V finiteWindowTransferWord
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    exact congrArg (fun H => ∫ᵛ y, H y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoreCoefficient T (UV i)]) (funext (fun y => mul_comm _ _))
  have hV' : F V' = 0 := by
    rw [funext hV_eq]
    dsimp only [F]
    rw [centeredCumulantTest_apply]
    exact hUnbalanced
  have hWord (i : Fin k) : selectedScalarAllocatedTransferWord w U col q alloc i (p i) =
      ((w.L : ℂ)⁻¹ ^ src i) • V' i := rfl
  simp_rw [hWord]
  have hEval := centeredCumulantTest_apply
    (Matrix.diagonal ((packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)))
    scalarPart (fun i => ((w.L : ℂ)⁻¹ ^ src i) • V' i)
  change F (fun i => ((w.L : ℂ)⁻¹ ^ src i) • V' i) = _ at hEval
  rw [← hEval, F.map_smul_univ, hV', smul_zero, mul_zero]

private theorem scalarAllocated_hasSum {k : ℕ}
    (term : (Fin 2 → Fin k) → (Fin k → SelectedScalarInputWord) → ℂ)
    (α : Fin k → Fin k → Fin 2 → Fin k) (val : Fin k → Fin k → ℂ)
    (hs : ∀ i l, HasSum (term (α i l)) (val i l)) :
    HasSum (fun p : (Fin k × Fin k) × (Fin k → SelectedScalarInputWord) =>
      term (α p.1.1 p.1.2) p.2) (∑ i, ∑ l, val i l) := by
  classical
  let I := (Fin k × Fin k) × (Fin k → SelectedScalarInputWord)
  let e : (Σ _ : Fin k × Fin k, Fin k → SelectedScalarInputWord) ≃ I := Equiv.sigmaEquivProd _ _
  let v (p : I) := term (α p.1.1 p.1.2) p.2
  have hAbs : Summable (fun p : Σ _ : Fin k × Fin k, Fin k → SelectedScalarInputWord => ‖v (e p)‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
      ⟨fun a => (hs a.1 a.2).summable.norm, Summable.of_finite⟩
  have hAll := (hasSum_fintype (fun p : Fin k × Fin k => val p.1 p.2)).sigma_of_hasSum
    (fun p => hs p.1 p.2) hAbs.of_norm
  change HasSum v (∑ i : Fin k, ∑ l : Fin k, val i l)
  have hprod : (∑ p : Fin k × Fin k, val p.1 p.2) = ∑ i, ∑ l, val i l :=
    Fintype.sum_prod_type (fun p : Fin k × Fin k => val p.1 p.2)
  exact hprod ▸ e.hasSum_iff.mp hAll

/-- The scalar logarithmic order is the sum over balanced restored
tuples when its three prepared jets have the signed masked word
representations for the fixed ordered colour pair. -/
theorem packet8_finiteWindowScalarModeTuple_hasSum_of_maskedTransferWords
    (w : Window) (g : ℝ) (j r : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let c := packet7InitialRadius w.D
    let k := r+1
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j))
    let b := basis (irDim c w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let d (i : Fin 2) := ∑ u, (fderiv ℂ (fun t => b.coord u (X t)) 0 (Pi.single i 1)) • b u
    let m := ∑ u, gmt20MixedDerivative (fun t => b.coord u (X t)) • b u
    let base (_ : Fin k) := X 0
    let Y (i l : Fin k) := if l = i then Function.update base i m
      else Function.update (Function.update base i (d 1)) l (d 0)
    (∀ i l h u, HasSum (fun p : SelectedScalarInputWord => b.coord u
        (Q (selectedScalarAllocatedTransferWord w U col q (![l,i] : Fin 2 → Fin k) h p)))
      (b.coord u (Q (Y i l h)))) →
    (∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation) →
    HasSum (fun p : SelectedP180ScalarTuple r =>
      finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) p).val U col q)
      (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J a j k)) := by
  classical
  intro c k P z X b Q d m base Y hx hV
  let C := P.shellCovariance c w.L j z
  let α (i l : Fin k) : Fin 2 → Fin k := ![l,i]
  let row (a : Fin 2 → Fin k) (h : Fin k) (p : SelectedScalarInputWord) :=
    selectedScalarAllocatedTransferWord w U col q a h p
  let term (a : Fin 2 → Fin k) (p : Fin k → SelectedScalarInputWord) :=
    (k.factorial : ℂ)⁻¹ * scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun h => splitAlg (substitute (row a h (p h))))))
  let val (i l : Fin k) := (k.factorial : ℂ)⁻¹ * scalarPart (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun h => splitAlg (substitute (Y i l h)))))
  have hread (V : Alg (irDim c w.L)) : scalarPart (Q V) = scalarPart V :=
    Packet7R1.nativeReceivingLowModeProjection_scalarPart c w.L j V
  have hs (i l : Fin k) : HasSum (term (α i l)) (val i l) := by
    apply HasSum.mul_left
    exact packet8_finiteWindowCumulant_hasSum_of_maskedRows w g j (row (α i l)) (Y i l)
      (fun h u => (hx i l h u).summable.norm) (hx i l) scalarPart hread
  let I := (Fin k × Fin k) × (Fin k → SelectedScalarInputWord)
  let v (p : I) := term (α p.1.1 p.1.2) p.2
  have hv : HasSum v (gmt20MixedDerivative (finiteWindowScalarLogOrder w g J a j k)) := by
    change HasSum v
      (gmt20MixedDerivative (fun t => scalarPart (stepLogCoefficient C (substitute (X t)) k)))
    rw [packet8_finiteWindowPreparedLogOrder_mixedDerivative_allocations w g J a j k hj hreg scalarPart]
    change HasSum v (∑ i : Fin k, ∑ l : Fin k, val i l)
    exact scalarAllocated_hasSum term α val hs
  let Good : Set I := {p | scalarAllocatedBalanced p.2}
  have hSupport : Function.support v ⊆ Good := fun p hp => by
    by_contra hn
    exact hp (scalarAllocatedCumulant_eq_zero w g j U col q hV (α p.1.1 p.1.2) p.2 hn)
  let A : Fin k × Fin k ≃ (Fin 2 → Fin k) :=
    { toFun := fun p => α p.1 p.2
      invFun := fun a => (a 1,a 0)
      left_inv := fun p => by cases p; rfl
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  let E : SelectedP180ScalarTuple r ≃ Good :=
    (selectedScalarTuple_allocatedWordsEquiv r).trans
      { toFun := fun p => ⟨(A.symm p.1,p.2.val),p.2.property⟩
        invFun := fun p => (A p.1.1,⟨p.1.2,p.2⟩)
        left_inv := fun p => by cases p; simp
        right_inv := fun p => Subtype.ext (by cases p; simp) }
  refine (E.hasSum_iff.mpr ((hasSum_subtype_iff_of_support_subset hSupport).mpr hv)).congr_fun
    fun p => ?_
  have hAlloc : α (p.allocate 1) (p.allocate 0) = p.allocate := by
    funext i
    fin_cases i <;> rfl
  change _ = term (α (p.allocate 1) (p.allocate 0))
    (fun i => ⟨⟨p.fields i,p.fields_even i,p.fields_positive i⟩,p.legs i⟩)
  rw [hAlloc]
  exact selectedScalarTuple_shapeRead_allocatedWords w g j r U col q p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
