-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalQuotientExcess
public import TiltedIsing.Impl.RG.CanonicalReferenceTranslation
public import TiltedIsing.Impl.RG.PeriodicLocalityHmsosTransport

/-! # Spatial covariance of the actual constrained quotient activity

§4.1.1 [`sec:canonical-extension`]. Translation reindexes the actual exact-support fiber,
preserves both HMSOS monotonicities and the excess, and therefore preserves
the extended activity sum without any summability premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- Exact-support subfibers correspond under arbitrary spatial translation. -/
def quotientLatticeShiftSupportFiberEquiv (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (v : Cube) (D : Set (TransverseQuotientSites Q)) :
    {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D} ≃
      {s : QuotientOneStepFiber Q (quotientLatticeShiftHeight h v) //
        quotientFiberDefectSupport Q (quotientLatticeShiftHeight h v) s =
          {q | q + QuotientAddGroup.mk (v.1,v.2.1) ∈ D}} := by
  apply (quotientLatticeShiftFiberEquiv h v).subtypeEquiv
  intro s
  change quotientFiberDefectSupport Q h s = D ↔
    quotientFiberDefectSupport Q (quotientLatticeShiftHeight h v)
      (quotientLatticeShiftFiberState h v s) = {q | q+QuotientAddGroup.mk (v.1,v.2.1) ∈ D}
  constructor
  · intro hs
    ext q
    rw [quotientLatticeShiftFiberState_support,hs]
    rfl
  · intro hs
    ext q
    have he := Set.ext_iff.mp hs (q-QuotientAddGroup.mk (v.1,v.2.1))
    rw [quotientLatticeShiftFiberState_support] at he
    simpa only [sub_add_cancel,Set.mem_setOf_eq] using he

/-- Both retained HMSOS coordinate monotonicities are preserved exactly. -/
theorem hmsosLocalMonotonicity_latticeShift_iff (v : Cube) (σ : Cube → Bool) :
    HMSOSLocalMonotonicity (latticeShiftSpin v σ) ↔ HMSOSLocalMonotonicity σ := by
  have hf (v : Cube) (σ : Cube → Bool) (hσ : HMSOSLocalMonotonicity σ) :
      HMSOSLocalMonotonicity (latticeShiftSpin v σ) := by
    have hs (c : Cube) (i : Fin 3) : stepCube c i + v = stepCube (c+v) i := by
      fin_cases i <;> ext <;> simp [stepCube,setCubeCoord,cubeCoord,Prod.add_def] <;> ring
    exact ⟨fun c => by simpa only [latticeShiftSpin,hs] using hσ.1 (c+v),
      fun c => by simpa only [latticeShiftSpin,hs] using hσ.2 (c+v)⟩
  exact ⟨fun h => by simpa only [latticeShiftSpin_inverse] using hf (-v) _ h,hf v σ⟩

/-- The Boltzmann weight uses the actual quotient excess and is unchanged
by arbitrary spatial translation. -/
theorem quotientLatticeShiftFiberState_weight (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (v : Cube) (β : ℝ) (s : QuotientOneStepFiber Q h) :
    quotientFiberBoltzmannWeight β Q (quotientLatticeShiftHeight h v)
        (quotientLatticeShiftFiberState h v s) = quotientFiberBoltzmannWeight β Q h s := by
  have hs : quotientFiberDefectSupport Q (quotientLatticeShiftHeight h v)
        (quotientLatticeShiftFiberState h v s) =
      {q | q+QuotientAddGroup.mk (v.1,v.2.1) ∈ quotientFiberDefectSupport Q h s} := by
    ext q
    exact quotientLatticeShiftFiberState_support h v s q
  unfold quotientFiberBoltzmannWeight quotientFiberExcess
  rw [hs]
  change Real.exp (-β * (quotientPreimageExcessOn Q (latticeShiftSpin v s.1)
    {q | q+QuotientAddGroup.mk (v.1,v.2.1) ∈ quotientFiberDefectSupport Q h s} : ℝ)) = _
  exact congrArg (fun E : ℕ => Real.exp (-β * (E : ℝ)))
    (quotientPreimageExcessOn_latticeShift Q s.1 s.2.1 v _)

/-- The actual HMSOS-restricted quotient activity is spatially covariant,
including noncontractible and whole-quotient supports. -/
theorem quotientHmsosDefectActivity_latticeShift (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (v : Cube) (D : Set (TransverseQuotientSites Q)) :
    quotientHmsosDefectActivity β Q (quotientLatticeShiftHeight h v)
        {q | q+QuotientAddGroup.mk (v.1,v.2.1) ∈ D} =
      quotientHmsosDefectActivity β Q h D := by
  classical
  let e := quotientLatticeShiftSupportFiberEquiv Q h v D
  unfold quotientHmsosDefectActivity
  rw [← e.tsum_eq]
  apply tsum_congr
  intro s
  change (if HMSOSLocalMonotonicity (latticeShiftSpin v s.val.val) then
    ENNReal.ofReal (quotientFiberBoltzmannWeight β Q (quotientLatticeShiftHeight h v)
      (quotientLatticeShiftFiberState h v s.val)) else 0) = _
  rw [hmsosLocalMonotonicity_latticeShift_iff,quotientLatticeShiftFiberState_weight]

end
end TiltedIsing.Impl.RG
