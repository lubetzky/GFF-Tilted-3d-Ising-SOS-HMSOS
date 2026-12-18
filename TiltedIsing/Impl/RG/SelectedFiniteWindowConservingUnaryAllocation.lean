-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsAt
import all TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # Incoming reads for an ordered one-mark allocation -/

public section

open MeasureTheory
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The one-mark successor reads the ordered restriction of the actual
two-slot amplitude history along the selected slot. Ordinary vertices
read the empty restriction of the very same history. -/
theorem P267ConservingSectorJetsAt.hasSum_unaryAllocated
    {w : Window} {g : ℝ} {j : ℕ} {U : SelectedPlaneWords} {a : Fin 3 → Bool → ℂ}
    (h : P267ConservingSectorJetsAt w g j U a) (hj : j ≤ jointStop w) (k : ℕ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hU : ∀ f m β col, Even f → 0 < f → m ≤ 1 → IsFiniteMeasure (U f m β col).variation)
    (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 1 → Fin 3) (q : Fin 1 → ℤ × ℤ)
    (hB : packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (q 0))) = 1) (s : Fin 2) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let K (_ : Fin 2) (χ : Bool) := a (col 0) χ • ((w.L : ℂ) • B)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g K
        (fun i e => t i * if e.2.1.val - e.1.val = q 0 then (w.L : ℂ) else 0) j))
    let D := ∑ v, fderiv ℂ (fun t => b.coord v (X t)) 0 (Pi.single s 1) • b v
    ScalarHistoryRegularity w g
      (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w) →
    ∀ (i l : Fin k) v, HasSum (fun p : SelectedScalarInputWord => b.coord v
      (Q (finiteWindowAllocatedTransferWord w U col q (fun _ => i) l p)))
      (b.coord v (Q (Function.update (fun _ : Fin k => X 0) i D l))) := by
  classical
  intro c Q b K X D hReg i l v
  let alloc : Fin 1 → Fin k := fun _ => i
  let n := finiteWindowAllocationDegree alloc l
  let slot (m : Fin n) := (finiteWindowAllocationSlots alloc).symm ⟨l,m⟩
  let σ (_ : Fin n) : Fin 2 := s
  let col' (_ : Fin 2) := col 0
  let q' (_ : Fin 2) := q 0
  have hStrict : StrictMono σ := by
    intro x y hxy
    have hh := finiteWindowAllocationSlots_strictMono alloc l hxy
    exact ((Subsingleton.elim (slot x) (slot y)).not_lt hh).elim
  have hn : n ≤ 1 := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : {a : Fin 1 // alloc a = l} → Fin 1) Subtype.val_injective
  letI (p : SelectedScalarInputWord) : IsFiniteMeasure (U p.1.val n p.2 (col' ∘ σ)).variation :=
    hU _ _ _ _ p.1.property.1 p.1.property.2 hn
  have hRead := finiteWindow_preparedTransferWord_hasSum_of_conserving w g K (fun _ _ => (w.L : ℂ))
    q' σ j hj hReg hModes (fun p : SelectedScalarInputWord => p.1.val) (fun p => p.1.property.1)
    (fun p => p.1.property.2) (fun p => Prod.fst ∘ p.2) (fun p => selectedPlaneDirections ∘ p.2)
    (fun p => U p.1.val n p.2 (col' ∘ σ)) (h B col' q' (fun _ => hB) n σ hStrict) v
  have hQ : q' ∘ σ = q ∘ slot := by
    funext a
    exact congrArg q (Subsingleton.elim 0 (slot a))
  have hCol : col' ∘ σ = col ∘ slot := by
    funext a
    exact congrArg col (Subsingleton.elim 0 (slot a))
  have hEqual : b.coord v (Q (Function.update (fun _ : Fin k => X 0) i D l)) =
      iteratedFDeriv ℂ n (fun t => b.coord v (Q (X t))) 0 (fun _ => Pi.single s 1) := by
    obtain ⟨r,hr,hProj⟩ := coord_receivingProjection c w.L j v
    rcases hr with hr | hr
    · have hZero (A) : b.coord v (Q A) = 0 := by rw [hProj,hr,zero_mul]
      simp only [hZero,iteratedFDeriv_fun_zero,Pi.zero_apply,zero_apply]
    · have hId (A) : b.coord v (Q A) = b.coord v A := by rw [hProj,hr,one_mul]
      simp only [hId]
      have hDegree : n = if i = l then 1 else 0 := by
        by_cases h : i = l <;> simp [n,alloc,finiteWindowAllocationDegree,Fintype.card_subtype,Finset.card_filter,h]
      by_cases hi : i = l
      · subst l
        rw [show n = 1 from hDegree.trans (ite_eq_left rfl)]
        simp only [Function.update_self,D,iteratedFDeriv_one_apply,Module.Basis.coord_apply,
          Module.Basis.repr_sum_self]
      · rw [show n = 0 from hDegree.trans (ite_eq_right hi)]
        simp [Function.update_of_ne (Ne.symm hi)]
  rw [hEqual]
  change HasSum (fun p : SelectedScalarInputWord => b.coord v (Q (finiteWindowTransferWord w
    (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) (q ∘ slot) (U p.1.val n p.2 (col ∘ slot)))))
    (iteratedFDeriv ℂ n (fun t => b.coord v (Q (X t))) 0 (fun _ => Pi.single s 1))
  simpa only [hQ,hCol] using hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
