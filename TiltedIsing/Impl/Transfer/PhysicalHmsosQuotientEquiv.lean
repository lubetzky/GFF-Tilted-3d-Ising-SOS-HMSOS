-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientFibers

/-! # Complete physical-height/quotient-state equivalence
§6.2.3 [`sec:hmsos-rooting`]: no slab witness or cutoff is counted in either fiber. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

/-- Recover the complete physical preimage from a retained RG state,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosReferenceFiber_ofQuotient {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (q : {q : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
      HMSOSLocalMonotonicity q.1}) : PhysicalHmsosReferenceFiber φ := by
  let τ := physicalHmsosQuotientSpin q.1
  let H := fun x => TiltedIsing.columnHeight τ x
  have hg := physicalHmsosQuotientSpin_graph q.1 q.2
  have he : occupiedCubeConfiguration H = τ := by
    funext c
    exact (hg (c.1,c.2.1) c.2.2).symm
  refine ⟨⟨H,physicalHmsosQuotientHeight_mem q.1 q.2⟩,?_⟩
  change tetris 0 (occupiedCubeConfiguration H) = φ.spin
  rw [he]
  funext c
  change decide (c.1 < charge (column q.1.1 (c.2.1,c.2.2))) = φ.spin c
  rw [q.1.2.2.2]
  exact (congrFun φ.quotientHeight_spin (c.2.1,c.2.2,c.1))

/-- Exact equivalence between complete physical height fibers and the
retained quotient configurations used in the RG gas, §6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosReferenceFiberEquiv {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    PhysicalHmsosReferenceFiber φ ≃
      {q : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
        HMSOSLocalMonotonicity q.1} where
  toFun := physicalHmsosReferenceFiber_toQuotient φ
  invFun := physicalHmsosReferenceFiber_ofQuotient φ
  left_inv H := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    dsimp [physicalHmsosReferenceFiber_ofQuotient,physicalHmsosReferenceFiber_toQuotient,
      physicalHmsosQuotientSpin,axisRotatedConfig,axisUnrotateCube]
    change TiltedIsing.columnHeight (occupiedCubeConfiguration H.1.1) x = H.1.1 x
    exact physicalHmsos_columnHeight_occupied H.1.1 x
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    funext c
    dsimp [physicalHmsosReferenceFiber_ofQuotient,physicalHmsosReferenceFiber_toQuotient,
      physicalHmsosQuotientSpin,axisRotatedConfig,axisUnrotateCube]
    change decide (c.2.1 < TiltedIsing.columnHeight (physicalHmsosQuotientSpin q.1)
      (c.2.2,c.1)) = q.1.1 c
    exact (physicalHmsosQuotientSpin_graph q.1 q.2 (c.2.2,c.1) c.2.1).symm

end
end TiltedIsing.Impl.Transfer
