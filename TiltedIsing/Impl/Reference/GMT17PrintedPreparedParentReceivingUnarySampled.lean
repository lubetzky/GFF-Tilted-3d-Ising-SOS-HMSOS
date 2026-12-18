-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryDirectedTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildKernel
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildKernel
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourOnePair
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSector
import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import Mathlib.Tactic

/-! # The sampled inherited unary test on all its fast valences -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.Grassmann
open scoped ENNReal

private theorem sampledInherited_value_zero_above
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ)
    (τ : ShellTree j) (n : ℕ) (hn : 2 * τ.valenceCap j < n) :
    (printedPreparedSampledChildKernel D a j s w z (.inr τ)).value n = 0 := by
  funext α x
  cases n with
  | zero => omega
  | succ n =>
    change ((n + 1).factorial : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin (n + 1)),
      (π.sign : ℂ) * jetRestoreRelative chartCellFermi
        (printedPreparedSampledChildRelative D a j s w z (.inr τ)) (n + 1) (α ∘ π) (x ∘ π)) = 0
    have hh (π : Equiv.Perm (Fin (n + 1))) : jetRestoreRelative chartCellFermi
        (printedPreparedSampledChildRelative D a j s w z (.inr τ)) (n + 1) (α ∘ π) (x ∘ π) = 0 := by
      simp only [jetRestoreRelative]
      split
      · rw [sampledChildRelative_zero_of_valence D a j s w z (.inr τ) n hn, zero_mul]
      · rfl
    simp only [hh, mul_zero, Finset.sum_const_zero]

private theorem unary_addr_value_zero_above
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (b : ℕ) (hK : ∀ n > 2 * b, K.value n = 0)
    (i : JetKernelOneStepCanonicalSelfIndex) (n : ℕ) (hi : b < i.datum.pairs) :
    (JetKernel.oneStepCanonicalSelf g i K).value n = 0 := by
  have ht : (i.datum.family.words 0).length = i.datum.pairs + i.datum.pairs + i.datum.external :=
    jetKernelOneStep_single_word_length i.datum.family
  have h := hK _ (by omega : 2 * b < (i.datum.family.words 0).length)
  rw [inheritedUnary_value_eq_of_inputSector g i K (JetKernel.zero chartCellFermi) h n]
  funext α x
  exact JetKernel.oneStepColorContraction_value_zero_of_input_zero g i.datum
    (fun _ => JetKernel.zero chartCellFermi) 0 (fun _ _ _ => rfl) _ α x

/-- The actual unary self-contraction of a sampled inherited child has
only the fast valences allowed by that child's valence cap. For each
valence the chart sum is the full directed row with its signed factor
and both ordering factorials. -/
theorem printedPreparedSampledInheritedUnary_hasSum_directed
    (D : InfraredShellData) (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1))
    (τ : ShellTree j) (r : ℝ)
    (hZ : ∀ i : Fin (j + 1), 1 + (s (Fin.castSucc i)).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s (Fin.castSucc i)).2)
    (ρ scale : ℝ) (hρ : 0 < ρ) (hscale : 0 < scale) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) 0 scale c₁ cΓ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let g : JetKernelOneStepPairingData chartCellFermi :=
      (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let K := printedPreparedSampledChildKernel D a j (s ∘ Fin.castSucc) r (s (Fin.last (j + 1))).2 (.inr τ)
    let φ := preparedParentCellProbe D q
    HasSum (fun i : JetKernelOneStepCanonicalSelfIndex =>
      (JetKernel.oneStepCanonicalSelf g i K).lowForm (2 * d) φ)
      (∑ m ∈ Finset.Ioc 0 (τ.valenceCap j),
        printedPreparedFibreFactor N * (pairNormalization m / (m.factorial : ℂ)^2) *
          ∑' u : (Fin N → JetLeg × Position) × (Fin (m + m) → JetLeg × Position),
            printedPreparedUnaryDirectedRow g K u.1 u.2 * ∏ i, φ.jetValue i (u.1 i).1 (u.1 i).2) := by
  classical
  intro N g K φ
  let b := τ.valenceCap j
  let A := JetKernelOneStepCanonicalSelfIndex
  let M := {m : ℕ // m ∈ Finset.Ioc 0 b}
  let fastValenceFintype : Fintype M := inferInstanceAs (Fintype ↥(Finset.Ioc 0 b))
  let I (m : M) := PrintedPreparedUnaryValences (m.val + m.val + N - 2) N
  let E (v : Σ m : M, I m) : A := v.2.val
  let F (i : A) := (JetKernel.oneStepCanonicalSelf g i K).lowForm (2 * d) φ
  have hE : Function.Injective E := by
    rintro ⟨m, i⟩ ⟨n, k⟩ h
    have he : i.val = k.val := h
    have hh := congrArg (fun i : A => i.1) he
    rw [i.property.1, k.property.1] at hh
    have hmn : m = n := Subtype.ext (by omega)
    subst n
    exact congrArg (Sigma.mk m) (Subtype.ext he)
  have hzero (i : A) (hi : i ∉ Set.range E) : F i = 0 := by
    suffices h : (JetKernel.oneStepCanonicalSelf g i K).value N = 0 by
      simp only [F, JetKernel.lowForm]
      change _ * (∑ a : Fin N → JetLeg, ∑' x, (JetKernel.oneStepCanonicalSelf g i K).value N a x *
        ∏ k, φ.jetValue k (a k) (x k)) = 0
      simp only [h, Pi.zero_apply, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
    by_cases he : i.datum.external = N
    · have hp := i.pairs_pos
      by_cases hb : i.datum.pairs ≤ b
      · let m : M := ⟨i.datum.pairs, Finset.mem_Ioc.mpr ⟨hp, hb⟩⟩
        have ht := i.datum.total_degree
        have hx := i.datum.external_eq
        simp only [Fin.sum_univ_one] at ht hx
        change i.1 + 2 = i.datum.pairs + i.datum.pairs + i.datum.external at ht
        change i.datum.external = i.1 - i.2.1.val at hx
        have hc := Finset.mem_range.mp i.2.1.property
        exact (hi ⟨⟨m, ⟨i, by dsimp only [m]; constructor <;> omega⟩⟩, rfl⟩).elim
      · exact unary_addr_value_zero_above g K b
          (fun _ hn => sampledInherited_value_zero_above D a j _ r _ τ _ hn) i N (by omega)
    · funext α x
      exact jetCanonicalSelf_value_eq_zero_of_ne g i K N α x (Ne.symm he)
  have H := (hE.hasSum_iff hzero).mp (hasSum_fintype (F ∘ E))
  rw [Fintype.sum_sigma] at H
  let Q : JetKernelTreeNormParameters := ⟨0, ρ, scale, hρ, hscale⟩
  have hφ := preparedParentCellProbe_summableFirst D (by omega) q
  have hK : K.FiniteAt Q.κ Q.ρ Q.s :=
    printedPreparedSampledChildKernel_finiteAt_zero D a j _ hZ hD r _ (.inr τ) ρ scale
  have htest (m : M) :=
    (printedPreparedUnaryValences_lowForm_eq_directed (n := 2 * d) (Finset.mem_Ioc.mp m.property).1
      (show Even (2 * d + 2) by exact ⟨d + 1, by omega⟩) g Q S hreserve K hK φ hφ).2
  let term (m : ℕ) := printedPreparedFibreFactor N * (pairNormalization m / (m.factorial : ℂ)^2) *
    ∑' u : (Fin N → JetLeg × Position) × (Fin (m + m) → JetLeg × Position),
      printedPreparedUnaryDirectedRow g K u.1 u.2 * ∏ i, φ.jetValue i (u.1 i).1 (u.1 i).2
  have hsum : (∑ m : M, ∑ i : I m, (F ∘ E) ⟨m, i⟩) =
      ∑ m ∈ Finset.Ioc 0 b, term m := by
    calc
      _ = ∑ m : M, term m.val := Finset.sum_congr rfl fun m _ => htest m
      _ = _ := Finset.sum_attach (Finset.Ioc 0 b) term
  exact hsum ▸ H

end TiltedIsing.Impl.Reference.GMT17Printed
