-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairRootTests
public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
import TiltedIsing.Impl.RG.RouteBProjectedPairAllocationTests
import TiltedIsing.Impl.RG.RouteBProjectedPairAllocationSum
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularFieldColorLimit

/-! # The outgoing pair test on the adapted shell -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The two marked predecessor tests give the full outgoing pair test.
The absolute relative-root sums cover the outer emission, and the joint
profile position masses cover the exchange inside each fixed allocation. -/
theorem packet8RouteB_orderedPair_outgoing_tested_eq
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    (U V : SourceWord → Raw) (K : JetKernel D.shell.p)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j)) (hU : U [] = K.value) (hV : V [] = K.value)
    (hCovU : PhysicalT2SourceCovariant D.shell.p U) (hCovV : PhysicalT2SourceCovariant D.shell.p V)
    (A B : Pt → ℂ) (hA : Summable (fun z => ‖A z‖)) (hB : Summable (fun z => ‖B z‖))
    (c : Fin 2 → Fin 3) (n : ℕ) (hn : 2 ≤ n)
    (hPos : ∀ W ∈ ({U,V} : Set _), ∀ m, 2 ≤ m →
      (Summable (fun z : Pt × (Fin m → JetLeg × Pt) =>
        ‖A z.1 * W [(z.1,c 0)] m (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) ∧
      (Summable (fun z : Pt × (Fin m → JetLeg × Pt) =>
        ‖B z.1 * W [(z.1,c 1)] m (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) ∧
      (Summable (fun z : (Pt × Pt) × (Fin m → JetLeg × Pt) =>
        ‖(A z.1.1 * B z.1.2) * W [(z.1.1,c 0),(z.1.2,c 1)] m
          (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)))
    (hLeft : ∀ m, 2 ≤ m → RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) m
      (routeBSmear₁ A (c 0) U) (routeBSmear₁ A (c 0) V))
    (hRight : ∀ m, 2 ≤ m → RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) m
      (routeBSmear₁ B (c 1) U) (routeBSmear₁ B (c 1) V))
    (hPair : ∀ m, 2 ≤ m → RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) m
      (routeBSmear₂ A B c U) (routeBSmear₂ A B c V)) :
    let g := sourceRGPairing D shells j
    (∀ W ∈ ({U,V} : Set _), ∀ a : Fin n → JetLeg,
      Summable (fun q : Pt × (OrderedFieldRoot × (Fin n → Pt)) =>
        ‖orderedFieldRoot g W [(0,c 0),(q.1,c 1)] q.2.1 n a q.2.2‖)) →
    RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) n
      (routeBSmear₂ A B c (orderedField g U)) (routeBSmear₂ A B c (orderedField g V)) := by
  intro g hMass
  have hColor {m : ℕ} (d : JetKernelOneStepColorDatum (m + 1)) :
      let F (W : SourceWord → Raw) : Raw :=
        routeBSmear₂ A B c (fun w k a x =>
          allocate w W (fun K => sourceRGRawColorContraction g (m + 1) d K k a x))
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) n (F U) (F V) := by
    intro F
    by_cases hd : n = d.external
    · subst n
      apply routeB_pairAllocate_smeared_tested_eq g d U V A B c _
      intro owner
      have hdg (i : Fin (m + 1)) : 2 ≤ (d.family.words i).length := by
        rw [d.length]
        omega
      exact routeB_pairAllocation_smeared_tested_eq D shells j H hs hρ d U V K hK hU hV A B c owner
        (fun W hW => ⟨(hPos W hW _ (hdg (owner 0))).1, (hPos W hW _ (hdg (owner 1))).2.1,
          (hPos W hW _ (hdg (owner 0))).2.2⟩)
        (hLeft _ (hdg (owner 0))) (hRight _ (hdg (owner 1))) (hPair _ (hdg (owner 0)))
    · intro φ hφ
      simp only [F, routeBSmear₂, allocate, sourceRGRawColorContraction_eq_zero_of_ne_degree
        g d _ _ _ hd, mul_zero, Finset.sum_const_zero, tsum_zero, zero_mul, summable_zero]
      exact ⟨fun _ => trivial, fun _ => trivial, trivial⟩
  refine packet8RouteB_orderedPair_tested_eq_of_relativeRootTests hCovU hCovV A B hA hB c n _ _
    (hMass U (Set.mem_insert _ _))
    (hMass V (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl))) ?_
  intro i
  rcases i with u | (d | ⟨m,d⟩)
  · intro φ hφ
    apply hPair n hn φ
    intro t b
    filter_upwards [hφ t b] with z hz
    have hz' : momentumNorm (D.A (z.re,z.im)) ≤ 2 * infraredScale D.shell (j + 1) := hz
    have hScale : 0 ≤ infraredScale D.shell j :=
      div_nonneg D.shell.dStar.property.le (by positivity)
    change momentumNorm (D.A (z.re,z.im)) ≤ 2 * infraredScale D.shell j
    rw [infraredScale_succ] at hz'
    linarith
  · simpa only [orderedFieldRoot, allocate_one] using hColor d.datum
  · let C : ℂ := ((m + 2).factorial : ℂ)⁻¹
    let F (W : SourceWord → Raw) : SourceWord → Raw := fun w k a x =>
      allocate w W (fun K => sourceRGRawColorContraction g (m + 2) d K k a x)
    have hSmear (W : SourceWord → Raw) :
        routeBSmear₂ A B c (fun w k a x => C * F W w k a x) =
          fun k a x => C * routeBSmear₂ A B c (F W) k a x := by
      funext k a x
      simp only [routeBSmear₂, mul_left_comm (A _ * B _) C, tsum_mul_left]
    change RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) n
      (routeBSmear₂ A B c (fun w k a x => C * F U w k a x))
      (routeBSmear₂ A B c (fun w k a x => C * F V w k a x))
    rw [hSmear U, hSmear V]
    intro φ hφ
    obtain ⟨h1,h2,hEq⟩ := hColor d φ hφ
    simp only [mul_assoc, tsum_mul_left, ← Finset.mul_sum]
    exact ⟨fun a => (h1 a).mul_left C, fun a => (h2 a).mul_left C, congrArg (C * ·) hEq⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
