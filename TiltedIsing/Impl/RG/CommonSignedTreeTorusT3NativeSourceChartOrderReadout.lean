-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartChildReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAbsoluteVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartHistory

/-! # Fixed-order mixed chart readout

The finite readout keeps exactly the nonconstant signed selections,
while the empty retained word stays in the scalar term.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sourcedBBFRescaledDatumChart_polynomial_zero_of_cap_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q k cap j m : ℕ}
    (pos : Fin m → Q[Γ]) (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hk : 2 ≤ k) (hcap : cap ≤ k - 2)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (ψ : JetLeg → Q[Γ] → GeneratorSpace j) :
    sourcedJetChartPolynomial Γ pos κ ρ (s / 2) cap ψ
      (sourcedBBFRescaledDatumChart Γ pos κ ρ s cg hρ hs 1 hk a g K) = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  unfold sourcedJetChartPolynomial
  change (∑ n : Fin cap, ∑ α : Fin (n.val + 2) → JetLeg, ∑ x : Fin (n.val + 2) → Q[Γ],
    (sourcedJetChartDecode Γ pos 2 κ ρ (s / 2)
      (sourcedJetChartOfDegree Γ pos 2 κ ρ (s / 2) hρ (by positivity) l
        (sourcedBBFRescaledOutput Γ ρ s cg 1 a g K)) n.val α x /
        ((n.val + 2).factorial : ℂ)) •
      ExteriorAlgebra.ιMulti ℂ (n.val + 2) (fun i => ψ (α i) (x i))) = 0
  apply Finset.sum_eq_zero
  intro n _
  have hn : n.val ≠ l := by omega
  simp only [sourcedJetChartOfDegree_decode, sourcedJetRowsOfDegree, dite_eq_right (Ne.symm hn),
    Pi.zero_apply, zero_div, zero_smul, Finset.sum_const_zero]

/-- A degree vector contributes the readout of the complete colour chart.
Every selection beyond the exterior dimension vanishes on both sides. -/
theorem finiteVolumeBBF_absoluteSelection_sum_eq_mixedColorChartPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d n j m : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κIn κ ρ s cg : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (c : Fin (r + 1) → SourcedBBFChild Γ)
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : JetLeg × Q[Γ] → Fin n)
    (ψ : JetLeg × Q[Γ] → GeneratorSpace j)
    (f : Fin (r + 1) → Fin (2 * d)) (pos : Fin m → Q[Γ]) :
    let dg := fun i => (f i).val
    let E := Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))
    let p := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let g := fun (l z : JetLeg × Q[Γ]) =>
      ((cg * s : ℝ) : ℂ)⁻¹ * ((p l.1)⁻¹ * (p z.1)⁻¹ * C (b l) (w z))
    (∑ i : Σ (e : {e // e ∈ E})
        (S : JetKernelOneStepSelections (fun i => dg i + 2) e.val),
        JetKernelOneStepColorFiber dg e.val S,
      ∑ y : {y : (k : Fin (r + 1)) → Fin ((f k).val + 2) → JetLeg × Q[Γ] //
          (fun k l => decide ((y k l).1.1.val % 2 = 0)) = i.2.2.val},
        finiteVolumeBBFAbsoluteSelectionPolynomial Γ
          (fun k => (c k).siteWordCoefficient τ κIn ρ s) C b w ψ f i.2.1 i.2.2.val y.val) =
      sourcedJetChartPolynomial Γ pos κ ρ (s / 2) (2 * j) (fun l z => ψ (l, z))
        (∑ i : Σ (e : {e // e ∈ E})
          (S : JetKernelOneStepSelections (fun i => dg i + 2) e.val),
          JetKernelOneStepColorFiber dg e.val S,
          let a := jetKernelOneStepDatumOfFiber (by omega) dg i.1.val i.2.1 i.2.2
          sourcedBBFRescaledDatumChart Γ pos κ ρ s cg hρ hs 1 a.nonconstant a.family g
            (fun k => (c k).kernel τ κIn s (a.degree k) (a.color k) (a.length k))) := by
  intro dg E p g
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let a := jetKernelOneStepDatumOfFiber (by omega) dg i.1.val i.2.1 i.2.2
  have hcount : a.external = ∑ k, i.1.val k := by
    unfold JetKernelOneStepColorDatum.external
    rw [jetKernelOneStepInputRole_external_count]
    rfl
  have ha : 2 ≤ a.external := a.nonconstant
  by_cases hc : a.external - 2 < 2 * j
  · exact finiteVolumeBBF_absoluteSelection_eq_mixedChildChartPolynomial Γ τ κIn κ ρ s cg
      hρ hs hcg c C b w ψ f i.2.1 i.2.2 pos hc
  · have hl : 2 * j < ∑ k, i.1.val k := by omega
    rw [finiteVolumeBBF_absoluteSelection_eq_zero_of_degree_gt Γ
      (fun k => (c k).siteWordCoefficient τ κIn ρ s) C b w ψ f i.2.1 i.2.2 hl]
    symm
    have hcap : 2 * j ≤ a.external - 2 := Nat.le_of_not_lt hc
    exact sourcedBBFRescaledDatumChart_polynomial_zero_of_cap_le Γ pos κ ρ s cg hρ hs
      a.nonconstant hcap a.family g
      (fun k => (c k).kernel τ κIn s (a.degree k) (a.color k) (a.length k))
      (fun l z => ψ (l, z))

end TiltedIsing.Impl.RG
