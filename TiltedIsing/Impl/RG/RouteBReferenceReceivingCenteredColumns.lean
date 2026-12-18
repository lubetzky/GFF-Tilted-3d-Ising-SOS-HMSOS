-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingCenteredShell
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingWickWeightedSum
import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts

/-! # Join the two centered native marked columns -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

universe u

private theorem routeBMarkedWickCenteredTest_smul
    (D : AdaptedInfraredCutoffData) (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ)
    (d : ℕ) (c : Fin d → Bool × Bool) (dirs : Fin d → List (Fin 2))
    (U : VectorMeasure ((Fin d ⊕ Fin 1) → ℝ × ℝ) ℂ) (a : ℂ) :
    routeBMarkedWickCenteredTest D n β p d c dirs (a • U) =
      a * routeBMarkedWickCenteredTest D n β p d c dirs U := by
  let M := markedPush (fun _ : Unit => d) (fun _ => U)
  haveI : IsFiniteMeasure (M ()).variation := complexMeasure_isFiniteMeasure_variation _
  have h (q : Fin (n+2) → ℝ × ℝ) :
      planeLabelTerm D (fun _ : Unit => d) (fun _ => c) (fun _ => dirs)
        (markedPush (fun _ : Unit => d) (fun _ => a • U)) (n+2) () β q =
      a * planeLabelTerm D (fun _ : Unit => d) (fun _ => c) (fun _ => dirs) M (n+2) () β q := by
    rw [show markedPush (fun _ : Unit => d) (fun _ => a • U) = fun l => a • M l by
      funext l
      exact VectorMeasure.map_smul a]
    exact planeLabelTerm_smul_label D _ _ _ M (fun _ => a) (n+2) () β q
  unfold routeBMarkedWickCenteredTest
  dsimp only
  rw [h p, mul_sub]
  split
  · exact congrArg (_ - ·) (h 0)
  · rw [mul_zero]

/-- Apply a common test to the untrimmed marked carry and Wick coefficients. -/
@[expose] noncomputable def routeBTestMarkedRows
    {I : Fin 2 → Type u} (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (test : RouteBMarkedWickTest ℂ) :
    I 1 ⊕ NativePositionMarkedWickIndex L → ℂ :=
  fun l => test (nativePositionMarkedUntrimmedDegree L l) (nativePositionMarkedUntrimmedColors L l)
    (nativePositionMarkedUntrimmedDirections L l) (nativePositionMarkedUntrimmedRows L D g j U l)

private theorem hasSum_markedRows_parts {I J : Type*} {f : I ⊕ J → ℂ} {x : ℂ}
    (h : HasSum f x) :
    ∃ a b, HasSum (fun i => f (.inl i)) a ∧ HasSum (fun j => f (.inr j)) b ∧ a + b = x := by
  have ha := (h.summable.comp_injective Sum.inl_injective).hasSum
  have hb := (h.summable.comp_injective Sum.inr_injective).hasSum
  refine ⟨_, _, ha, hb, ?_⟩
  exact ((ha.sum hb).congr_fun (fun l => by cases l <;> rfl)).unique h

private theorem centeredCarry_hasSum_join_nativeColumns
    {I J K : Fin 2 → Type u} (O : NativePositionWordLabels I)
    (L : NativePositionWordLabels J) (M : NativePositionWordLabels K)
    (U : ∀ l : I 0, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : NativePositionWords L) (Z : NativePositionWords M) (a b : ℂ)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j n : ℕ) (β : Fin (n+2) → Fin 4)
    (p : Fin (n+2) → ℝ × ℝ) {x y : ℂ} :
    let test := routeBMarkedWickCenteredTest D n β p
    let left (l : J 1) := routeBTestMarkedRows (nativeColumnLabels O L)
      (nativeColumnWords O L U (V 1)) D g j test (.inl l)
    let right (l : K 1) := routeBTestMarkedRows (nativeColumnLabels O M)
      (nativeColumnWords O M U (Z 1)) D g j test (.inl l)
    let S := nativePositionSumWordLabels L M
    let H := nativeColumnLabels O S
    let F := nativeColumnWords O S U (nativePositionSumWords (A := L) (B := M) (a • V) (b • Z) 1)
    HasSum left x → HasSum right y →
    HasSum (fun l => routeBTestMarkedRows H F D g j test (.inl l)) (a*x+b*y) := by
  intro test left right S H F hL hR
  let f := Sum.elim (fun l => a * left l) (fun l => b * right l)
  have h : HasSum f (a*x+b*y) := HasSum.sum (f := f) (hL.mul_left a) (hR.mul_left b)
  have hs := routeBMarkedWickCenteredTest_smul D n β p
  refine h.congr_fun fun l => ?_
  rcases l with l | l
  · let c := (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2)
    change test (L.degree 1 l) (L.colors 1 l) (L.directions 1 l) (c • (a • V 1 l)) =
      a * test (L.degree 1 l) (L.colors 1 l) (L.directions 1 l) (c • V 1 l)
    rw [smul_comm c a]
    exact hs _ _ _ _ a
  · let c := (nativeDivisor D g j)⁻¹ ^ (M.degree 1 l / 2)
    change test (M.degree 1 l) (M.colors 1 l) (M.directions 1 l) (c • (b • Z 1 l)) =
      b * test (M.degree 1 l) (M.colors 1 l) (M.directions 1 l) (c • Z 1 l)
    rw [smul_comm c b]
    exact hs _ _ _ _ b

/-- The joined marked input has the sum of the two weighted native
centered readouts, with the ordinary words shared in every Wick term. -/
theorem routeB_centeredRows_hasSum_of_weightedColumns
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ {I J K : Fin 2 → Type u} (O : NativePositionWordLabels I)
        (L : NativePositionWordLabels J) (M : NativePositionWordLabels K)
        (U : ∀ l : I 0, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : NativePositionWords L) (Z : NativePositionWords M) (a b : ℂ),
        let S := nativePositionSumWordLabels L M
        let H := nativeColumnLabels O S
        let F : NativePositionWords H := nativeColumnWords O S U (nativePositionSumWords V Z 1)
        let F' : NativePositionWords H := nativeColumnWords O S U
          (nativePositionSumWords (A := L) (B := M) (a • V) (b • Z) 1)
        (∀ m l k, (H.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(F m l).variation) < ⊤) →
        ∀ (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ) {x y : ℂ},
          let test := routeBMarkedWickCenteredTest D n β p
          HasSum (routeBTestMarkedRows (nativeColumnLabels O L)
            (nativeColumnWords O L U (V 1)) D g j test) x →
          HasSum (routeBTestMarkedRows (nativeColumnLabels O M)
            (nativeColumnWords O M U (Z 1)) D g j test) y →
          HasSum (routeBTestMarkedRows H F' D g j test) (a*x+b*y) := by
  obtain ⟨cap, hcap, hWick⟩ := routeBTestMarkedWick_hasSum_of_weightedColumns P
  refine ⟨cap, hcap, ?_⟩
  intro i g j D R hz κ hκ hκcap I J K O L M U V Z a b S H F F' hDirs hMass n β p x y test hL hR
  obtain ⟨lc, lw, hLC, hLW, hl⟩ := hasSum_markedRows_parts hL
  obtain ⟨rc, rwk, hRC, hRW, hr⟩ := hasSum_markedRows_parts hR
  have hs := routeBMarkedWickCenteredTest_smul D n β p
  have hwL : HasSum (routeBTestMarkedWick (nativeColumnLabels O L)
      (nativeColumnWords O L U (V 1)) D g j (fun d c ds m => test d c ds (a • m))) (a*lw) :=
    (hLW.mul_left a).congr_fun fun t => hs _ _ _ _ a
  have hwR : HasSum (routeBTestMarkedWick (nativeColumnLabels O M)
      (nativeColumnWords O M U (Z 1)) D g j (fun d c ds m => test d c ds (b • m))) (b*rwk) :=
    (hRW.mul_left b).congr_fun fun t => hs _ _ _ _ b
  have hw := hWick i g j hz κ hκ hκcap O L M U V Z a b hDirs hMass test hwL hwR
  have hc := centeredCarry_hasSum_join_nativeColumns O L M U V Z a b D g j n β p hLC hRC
  have h := HasSum.sum (f := routeBTestMarkedRows H F' D g j test) hc hw
  have hValue : a*lc+b*rc+(a*lw+b*rwk) = a*x+b*y := by
    rw [← hl, ← hr]
    ring
  exact hValue ▸ h

end TiltedIsing.Impl.Reference.Packet7R1
