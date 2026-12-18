-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFieldAllocation
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllocationMass

/-! # Adapted tests of a marked colour contraction -/

public section

namespace TiltedIsing.Impl.RG

/-- At the next shell the complete colour contribution agrees after
replacing its marked inputs by tested-equal inputs. Both tested position
sums are absolutely convergent at every outgoing jet word. -/
theorem sourceRGRawColorContraction_tested_eq_of_markedChildren
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (K L : Fin (r + 1) → SourceRGRawKernel) (marked : Finset (Fin (r + 1)))
    (root : Fin (r + 1)) (hroot : root ∈ marked)
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    (hOrd : ∀ i, i ∉ marked → ∃ W : JetKernel D.shell.p,
      W.FiniteAt κ ρ (infraredScale D.shell j) ∧ K i = W.value ∧ L i = K i)
    (hTest : ∀ i, i ∈ marked →
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words i).length (K i) (L i)) :
    RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) d.external
      (sourceRGRawColorContraction (sourceRGPairing D shells j) (r + 1) d K)
      (sourceRGRawColorContraction (sourceRGPairing D shells j) (r + 1) d L) := by
  intro φ hφ
  let g := sourceRGPairing D shells j
  let mask (i : Fin (r + 1)) (a : Fin (d.family.words i).length → Fin 4) :=
    ∀ l, ((a l).val % 2 = 0 ↔ d.color i (Fin.cast (d.length i) l) = true)
  have hLen (i : Fin (r + 1)) : 2 ≤ (d.family.words i).length := by
    rw [d.length]
    omega
  have hEven (i : Fin (r + 1)) : Even (d.family.words i).length := by
    rw [d.length]
    exact d.even i
  have hRead (V : Fin (r + 1) → SourceRGRawKernel) (a : Fin d.external → JetLeg)
      (x : Fin d.external → ℤ × ℤ) :
      sourceRGRawColorContraction g (r + 1) d V d.external a x =
        jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
          d.family g.value (sourceRGRawMaskedInput (q := d.pairs) (n := d.external)
            d.family d.mask V) a x := by
    have hd : d.external =
        firstTreeRoleCount (jetKernelOneStepInputRole d.selection
          (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external := rfl
    simp only [sourceRGRawColorContraction, sourceRGRawSector, dite_eq_left hd]
    rfl
  have hEq := sourceRGRawFieldOccurrence_tested_eq_of_markedChildren D shells j H
    (q := d.pairs) (n := d.external) d.nonconstant d.family hLen hEven mask K L marked
    hs hρ hOrd hTest φ hφ
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hAbs (V : Fin (r + 1) → SourceRGRawKernel)
      (hVOrd : ∀ i, i ∉ marked → ∃ W : JetKernel D.shell.p,
        W.FiniteAt κ ρ (infraredScale D.shell j) ∧ V i = W.value)
      (hV : ∀ i, i ∈ marked → Summable (fun z :
        Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) =>
          ‖V i (d.family.words i).length (Prod.fst ∘ z) (Prod.snd ∘ z)‖))
      (a : Fin d.external → JetLeg) :
      Summable (fun x => sourceRGRawColorContraction g (r + 1) d V d.external a x *
        ∏ i, φ.jetValue i (a i) (x i)) := by
    let R := Real.sqrt (cΓ * infraredScale D.shell j)
    have hMass := sourceRGRawCompleteMajorant_of_markedPositionMass
      (q := d.pairs) (n := d.external) G hs hρ d.family hLen d.mask V marked root hroot
      hVOrd hV R (Real.sqrt_nonneg _)
    exact sourceRGRawColorContraction_test_summable_of_completeMajorant d G hs V hMass a φ
  refine ⟨hAbs K ?_ ?_, hAbs L ?_ ?_, ?_⟩
  · intro i hi
    obtain ⟨W, hW, hK, _⟩ := hOrd i hi
    exact ⟨W, hW, hK⟩
  · intro i hi
    exact ((hTest i hi).adaptedPositionMass D j (d.family.words i).length).1
  · intro i hi
    obtain ⟨W, hW, hK, hLK⟩ := hOrd i hi
    exact ⟨W, hW, hLK.trans hK⟩
  · intro i hi
    exact ((hTest i hi).adaptedPositionMass D j (d.family.words i).length).2
  · let read (W : Fin (r + 1) → SourceRGRawKernel) (a : Fin d.external → JetLeg)
        (x : Fin d.external → ℤ × ℤ) :=
      sourceRGRawColorContraction g (r + 1) d W d.external a x
    change (∑ a, ∑' x, read K a x * ∏ i, φ.jetValue i (a i) (x i)) =
      ∑ a, ∑' x, read L a x * ∏ i, φ.jetValue i (a i) (x i)
    simp only [read, hRead]
    exact hEq

end TiltedIsing.Impl.RG
