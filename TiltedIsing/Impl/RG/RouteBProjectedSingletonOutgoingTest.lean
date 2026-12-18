-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSingletonRootTests
import TiltedIsing.Impl.RG.RouteBProjectedSingletonAllocationTest
import all TiltedIsing.Impl.RG.DensityInitialContractions
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularFieldColorLimit

/-! # Propagation of the singleton test through the ordered field -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The incoming singleton test propagates through the original carry,
self-contractions and branching allocations at the next shell. -/
theorem packet8RouteB_orderedSingleton_outgoing_tested_eq
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    (U V : SourceWord → Raw) (K : JetKernel D.shell.p)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j)) (hU : U [] = K.value) (hV : V [] = K.value)
    (hCovU : PhysicalT2SourceCovariant D.shell.p U) (hCovV : PhysicalT2SourceCovariant D.shell.p V)
    (A : Pt → ℂ) (hA : Summable (fun z => ‖A z‖)) (c : Fin 3) (n : ℕ) (hn : 2 ≤ n)
    (hPos : ∀ W ∈ ({U,V} : Set _), ∀ m, 2 ≤ m →
      Summable (fun z : Pt × (Fin m → JetLeg × Pt) =>
        ‖A z.1 * W [(z.1,c)] m (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (hSingle : ∀ m, 2 ≤ m → RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) m
      (routeBSmear₁ A c U) (routeBSmear₁ A c V)) :
    let g := sourceRGPairing D shells j
    (∀ W ∈ ({U,V} : Set _), ∀ a : Fin n → JetLeg,
      Summable (fun q : OrderedFieldRoot × (Fin n → Pt) =>
        ‖orderedFieldRoot g W [(0,c)] q.1 n a q.2‖)) →
    RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) n
      (routeBSmear₁ A c (orderedField g U)) (routeBSmear₁ A c (orderedField g V)) := by
  classical
  intro g hMass
  have hColor {m : ℕ} (d : JetKernelOneStepColorDatum (m + 1)) :
      let F (W : SourceWord → Raw) : Raw :=
        routeBSmear₁ A c (fun w k a x =>
          allocate w W (fun K => sourceRGRawColorContraction g (m + 1) d K k a x))
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) n (F U) (F V) := by
    intro F
    by_cases hd : n = d.external
    · subst n
      let row (i : Fin (m + 1)) (W : SourceWord → Raw) (z : Pt) : Raw := fun n a x =>
        A z * sourceRGRawColorContraction g (m + 1) d
          (Function.update (fun _ => W []) i (W [(z,c)])) n a x
      let term (i : Fin (m + 1)) (W : SourceWord → Raw) : Raw := fun n a x => ∑' z, row i W z n a x
      have hAlloc (i : Fin (m + 1)) :=
        routeB_singletonAllocation_smeared_tested_eq D shells j H hs hρ d U V K hK hU hV A c i
          (fun W hW => hPos W hW _ (by rw [d.length]; omega)) (hSingle _ (by rw [d.length]; omega))
      have hRaw (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _))
          (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
          F W d.external a x = ∑ i, term i W d.external a x := by
        have hAbs (i : Fin (m + 1)) : Summable (fun z => row i W z d.external a x) :=
          (((hAlloc i).1 W hW a).prod_factor x).of_norm
        simp only [F, routeBSmear₁, allocate_singleton_eq_sum_update, Finset.mul_sum]
        exact Summable.tsum_finsetSum (fun i _ => hAbs i)
      intro φ hφ
      let test (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :=
        ∏ i, φ.jetValue i (a i) (x i)
      have hTests (i : Fin (m + 1)) := (hAlloc i).2 φ hφ
      have hSum (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _))
          (hT : ∀ i, ∀ a, Summable (fun x => term i W d.external a x * test a x)) :
          (∀ a, Summable (fun x => F W d.external a x * test a x)) ∧
          (∑ a, ∑' x, F W d.external a x * test a x) =
            ∑ i, ∑ a, ∑' x, term i W d.external a x * test a x := by
        refine ⟨fun a => (summable_sum (s := Finset.univ) (fun i _ => hT i a)).congr ?_, ?_⟩
        · intro x
          rw [hRaw W hW, Finset.sum_mul]
        · simp_rw [hRaw W hW, Finset.sum_mul, Summable.tsum_finsetSum (fun i _ => hT i _)]
          exact Finset.sum_comm
      have h1 := hSum U (Set.mem_insert _ _) (fun i => (hTests i).1)
      have h2 := hSum V (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl))
        (fun i => (hTests i).2.1)
      refine ⟨h1.1, h2.1, ?_⟩
      change (∑ a, ∑' x, F U d.external a x * test a x) =
        ∑ a, ∑' x, F V d.external a x * test a x
      rw [h1.2,h2.2]
      exact Finset.sum_congr rfl (fun i _ => (hTests i).2.2)
    · intro φ hφ
      simp only [F, routeBSmear₁, allocate, sourceRGRawColorContraction_eq_zero_of_ne_degree
        g d _ _ _ hd, mul_zero, Finset.sum_const_zero, tsum_zero, zero_mul, summable_zero]
      exact ⟨fun _ => trivial, fun _ => trivial, trivial⟩
  refine packet8RouteB_orderedSingleton_tested_eq_of_rootTests hCovU hCovV A hA c n _ _
    (hMass U (Set.mem_insert _ _))
    (hMass V (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl))) ?_
  intro i
  rcases i with u | (d | ⟨m,d⟩)
  · intro φ hφ
    apply hSingle n hn φ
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
        routeBSmear₁ A c (fun w k a x => C * F W w k a x) =
          fun k a x => C * routeBSmear₁ A c (F W) k a x := by
      funext k a x
      simp only [routeBSmear₁, mul_left_comm (A _) C, tsum_mul_left]
    change RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) n
      (routeBSmear₁ A c (fun w k a x => C * F U w k a x))
      (routeBSmear₁ A c (fun w k a x => C * F V w k a x))
    rw [hSmear U, hSmear V]
    intro φ hφ
    obtain ⟨h1,h2,hEq⟩ := hColor d φ hφ
    simp only [mul_assoc, tsum_mul_left, ← Finset.mul_sum]
    exact ⟨fun a => (h1 a).mul_left C, fun a => (h2 a).mul_left C, congrArg (C * ·) hEq⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
