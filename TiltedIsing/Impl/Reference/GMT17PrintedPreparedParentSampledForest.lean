-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFastEntry
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import Mathlib.Tactic

/-! # Insert the sampled matrix in the actual printed forest -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann

/-- The matrix entry on two original slots, with both sampling sums
performed before the entry is used in a tree line or residual matrix. -/
@[expose] noncomputable def preparedParentSampledFastEntry (D : InfraredShellData)
    {j : ℕ} (h : Hist j) (α β : Fin 4) (F G : PlaneField) : ℂ :=
  let g := ((chartCellCandidate D).pair h).value
  ∑' a : (Fin 2 → ℤ) × (Fin 2 → ℤ),
    preparedParentSampledFastField D j α F a.1 * preparedParentSampledFastField D j β G a.2 *
      g ((α, JetMultiIndex.zero), (a.1 0, a.1 1)) ((β, JetMultiIndex.zero), (a.2 0, a.2 1))

/-- Resolve all fast original occurrences into the sampled charge
stencils and evaluate the signed forest with that matrix. The species,
fast order, external shuffle and residual masks are the original data. -/
noncomputable def preparedParentSampledFastWeight (D : InfraredShellData)
    {j s d : ℕ} (h : Hist j) (A : PlaneWickDatum (s + 1) d)
    (α : PlaneSlot A.degree → Fin 4) (F : PlaneSlot A.degree → PlaneField) : ℂ := by
  classical
  let fast := planeInternalSlots A
  let black := fun i => (α i).val % 2 == 0
  let left := fast.filter black
  let right := fast.filter (fun i => !black i)
  exact if fast.isEmpty then 0 else
    if hb : right.length = left.length then
      let σ := Classical.choose (preparedParentFastOrder_existsUnique A black).exists
      let b := left.get
      let w := fun i => right.get (Fin.cast hb.symm i)
      let M := Matrix.of fun i k => preparedParentSampledFastEntry D h (α (b i)) (α (w k))
        (F (b i)) (F (w k))
      (planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization left.length) *
        gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ w) M
    else 0

/-- At a positive shell the actual printed fast weight equals the
sampled signed weight for the same selected word. The signed forest
formula is applied to the whole residual determinant after the entry
identities, so every selected row retains the same sign and minors. -/
theorem preparedParentChargeFastWeight_eq_sampled (D : InfraredShellData) {j s d : ℕ}
    (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (A : PlaneWickDatum (s + 1) d) (α : PlaneSlot A.degree → Fin 4)
    (F : PlaneSlot A.degree → PlaneField) :
    preparedParentChargeFastWeight A j (KernelChart.z h) α F =
      preparedParentSampledFastWeight D h A α F := by
  classical
  unfold preparedParentChargeFastWeight preparedParentSampledFastWeight
  dsimp only
  split_ifs with he hbal
  · rfl
  · let fast := planeInternalSlots A
    let black := fun i => (α i).val % 2 == 0
    let left := fast.filter black
    let right := fast.filter (fun i => !black i)
    let b := left.get
    let w (i : Fin left.length) := right.get (Fin.cast hbal.symm i)
    let G := fun i => preparedParentChargeComponent (α i) (F i)
    let B := Sigma.fst ∘ b
    let W := Sigma.fst ∘ w
    let C := planeFieldCovariance (chartNativeFourierLine j (KernelChart.z h))
    let M := Matrix.of fun i k => C (G (b i)) (G (w k))
    let M' := Matrix.of fun i k => preparedParentSampledFastEntry D h (α (b i)) (α (w k))
      (F (b i)) (F (w k))
    have hb (i : Fin left.length) : (α (b i)).val % 2 = 0 :=
      beq_iff_eq.mp (List.mem_filter.mp (List.get_mem left i)).2
    have hw (i : Fin left.length) : (α (w i)).val % 2 = 1 := by
      have hi := (List.mem_filter.mp (List.get_mem right (Fin.cast hbal.symm i))).2
      change (!((α (w i)).val % 2 == 0)) = true at hi
      have hn : (α (w i)).val % 2 ≠ 0 := by
        intro e
        simp [e] at hi
      omega
    have hM : M' = M := by
      ext i k
      exact (preparedParentChargeFastEntry_hasSum D hj h hz
        (α (b i)) (α (w k)) (hb i) (hw k) (F (b i)) (F (w k))).tsum_eq
    let σ := Classical.choose (preparedParentFastOrder_existsUnique A black).exists
    let c := planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization left.length
    change c * _ = c * gaussianReplicaConnectedMoment B W M'
    rw [hM, gaussianReplicaConnectedMoment_signed_tree_expansion]
  · rfl

end TiltedIsing.Impl.Reference.GMT17Printed
