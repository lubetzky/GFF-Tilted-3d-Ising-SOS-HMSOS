-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOutsideFieldSupport
public import TiltedIsing.Impl.RG.RouteBReferenceTaylorConsumers
import TiltedIsing.Impl.RG.RouteBReferenceRawProjection
import Mathlib.Tactic

/-! # The zero-transfer test of the shell-zero sampled singleton -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private def routeB_bilinearSourceAnchor : (Fin 2 → Pt) ≃ RGAnchoredPositionTuple 2 where
  toFun x := ⟨![0, x 1 - x 0, -x 0], rfl⟩
  invFun y := ![-y.val 2, y.val 1 - y.val 2]
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv y := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact y.property.symm
    · simp
    · simp

private theorem routeB_bilinearFermiPhase
    (p : Fin 2 → ℝ × ℝ) (i : Fin 2) (x : Fin 2 → Pt) (t : Pt) :
    (∏ l : Fin 2, renormalizedLatticeCharacter
      (referencePlanar_legMomentum p (![jetBlackLabel i, jetWhiteLabel i] l)) (x l + t)) =
      ∏ l : Fin 3, o4WardSamplingPhase ((![p i, -p i, 0] : Fin 3 → ℝ × ℝ) l)
        (rgIntegerDisplacement ((routeB_bilinearSourceAnchor x).val l)) := by
  have hB : referencePlanar_legMomentum p (jetBlackLabel i) = p i := by
    fin_cases i <;> rfl
  have hW : referencePlanar_legMomentum p (jetWhiteLabel i) = -p i := by
    fin_cases i <;> rfl
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, hB, hW]
  simp [routeB_bilinearSourceAnchor, renormalizedLatticeCharacter, o4WardSamplingPhase,
    sourceMomentumDot, momentumPairing, rgIntegerDisplacement, ← Complex.exp_add]
  ring_nf

/-- At shell zero the direct Taylor-seed carry at raw momentum zero
tests the sampling filter at the signed Fermi momenta. It vanishes
when the field filter rejects the Fermi point in the principal cell. -/
theorem routeBTaylorSeed_sourceCarry_zero_of_fermiCutoff
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi) (e : CoefficientRgEdge) (i : Fin 2)
    (hp : ∀ (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) k,
      ∀ᵐ x ∂(V 2 1 (by decide) χ α k).variation, x (.inl 0) = 0) :
    let G := physicalNativeShellChart A
    ‖G.shell.p i‖ ≤ Real.pi →
    jetCircularSamplingCutoff (jetEnlargedSamplingRadius G 0) (G.shell.p i) = 0 →
    (routeBTaylorSeed (packet8RouteBReferenceMixedRun A b g c V hfin)).toPrimitive.sourceCarry
      0 e i i = 0 := by
  classical
  intro G hπ hcut
  let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel i, jetWhiteLabel i] l, JetMultiIndex.zero)
  let α := packet7C3SeedLabelEquiv G 2 (fun l => referenceTorus_jetToLabel (a l).1)
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  let p := routeBReferenceFieldPerm (m := 1) (f := 2) (by decide)
  let q : Fin 3 → ℝ × ℝ := ![G.shell.p i, -G.shell.p i, 0]
  let weight (χ : Fin 1 → Bool) :=
    ∏ l, c e.2 (referenceLatticeOrientedFlavor G (if χ l then 0 else 1)) /
      ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ l then 1 else -1))
  have hqsum : ∑ l, q l = 0 := by simp [q, Fin.sum_univ_succ]
  have hq (l) : ‖q l‖ ≤ Real.pi := by
    fin_cases l <;> simp [q, hπ, Real.pi_pos.le]
  have hcut' : jetCircularSamplingCutoff (routeBReferenceSlotRadius G 2 1 (by decide) b 0)
      (q 0) = 0 := by
    simpa [routeBReferenceSlotRadius, nativeUVC3LatticeSlots_zero, q] using hcut
  have H := routeBReferenceUVSample_mixed_projected_hasSum_zero_of_cutoff G g V 2 1
    (by decide) α weight (fun π χ => hfin 2 1 (by decide) χ (α ∘ π))
    (fun π χ k => hp χ (α ∘ π) k) b hb hbπ q hqsum hq 0 hcut'
  let C : ℂ := (1 + nativeStepRatio G g 0)⁻¹ ^ (2 / 2 : ℕ) *
    ((Nat.factorial 2 : ℂ) * (Nat.factorial 1 : ℂ) * (packet7C3SeedPhysicalFactor G 2 : ℂ))
  have hs := routeB_bilinearSourceAnchor.hasSum_iff.mpr (H.mul_left C)
  let B := routeBTaylorSeed (packet8RouteBReferenceMixedRun A b g c V hfin)
  have hrow (x : Fin 2 → Pt) :
      B.initial (e, []) 2 a (fun l => x l + anchor e) =
        C * (((Nat.factorial 2 : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          ∑ χ, weight χ * routeBReferenceMixedSample G 2 1 (by decide) b
            (W 2 1 (by decide) χ (α ∘ π))
            (jetRelativePermute (p π) (routeB_bilinearSourceAnchor x)).val) *
          ∏ l, o4WardSamplingPhase (q l)
            (rgIntegerDisplacement ((routeB_bilinearSourceAnchor x).val l))) := by
    have hf : 2 ≤ 2 ∧ Even 2 ∧ InfraredBalancedLabels (fun l => (a l).1) := by
      refine ⟨by decide, by decide, ?_⟩
      change InfraredBalancedLabels ![jetBlackLabel i, jetWhiteLabel i]
      unfold InfraredBalancedLabels
      rw [show (Finset.univ : Finset (Fin 2)) = {0,1} from by decide]
      fin_cases i <;> norm_num [Finset.filter_insert, Finset.filter_singleton, Matrix.cons_val_one,
        jetBlackLabel, jetWhiteLabel]
    have he : ((e, []) : PosWord).2.length ≤ 1 := by simp
    have hsource := routeBReferenceMixedSource_eq_projectedRow G b g c W (e, []) he 2 a
      (fun l => x l + anchor e) hf (fun _ => rfl)
    let y : RGAnchoredPositionTuple 2 :=
      ⟨fun l => Sum.elim (fun j => x j + anchor e) (anchor ∘ ([e] : List CoefficientRgEdge).get)
        (nativeUVC3LatticeSlots 2 1 hf.1 l) - (x 0 + anchor e), by exact sub_self _⟩
    have hy : y = routeB_bilinearSourceAnchor x := by
      apply Subtype.ext
      funext l
      fin_cases l
      · exact sub_self _
      · change x 1 + anchor e - (x 0 + anchor e) = x 1 - x 0
        abel
      · change anchor e - (x 0 + anchor e) = -x 0
        abel
    have hget (l : Fin 1) : ([e] : List CoefficientRgEdge).get l = e := by
      rw [Subsingleton.elim l 0]
      rfl
    have hsource' :
        routeBReferenceMixedSource G b g c W (e, []) 2 a (fun l => x l + anchor e) =
          ((Nat.factorial 2 : ℂ) * (Nat.factorial 1 : ℂ) * (packet7C3SeedPhysicalFactor G 2 : ℂ)) *
          ((Nat.factorial 2 : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
            ∑ χ, weight χ * routeBReferenceMixedSample G 2 1 (by decide) b
              (W 2 1 (by decide) χ (α ∘ π)) (jetRelativePermute (p π) y).val) *
          ∏ l : Fin 2, renormalizedLatticeCharacter
            (referencePlanar_legMomentum G.shell.p (a l).1) (x l + anchor e) := by
      dsimp only [Prod.fst, Prod.snd, List.length_cons, List.length_nil, Nat.zero_add] at hsource
      simp only [α, p, y, weight, hget, Function.comp_apply, Nat.zero_add] at hsource ⊢
      exact hsource
    change (Nat.factorial 1 : ℂ)⁻¹ * ((1 + nativeStepRatio G g 0)⁻¹ ^ (2 / 2 : ℕ) *
      routeBReferenceMixedSource G b g c W (e, []) 2 a (fun l => x l + anchor e)) = _
    rw [hsource', hy, show _ = _ from routeB_bilinearFermiPhase G.shell.p i x (anchor e)]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, mul_one, C, q, ← mul_assoc]
  have h0 : HasSum (fun x : Fin 2 → Pt => B.initial (e, []) 2 a (fun l => x l + anchor e)) 0 := by
    rw [mul_zero] at hs
    refine hs.congr_fun fun x => ?_
    exact hrow x
  change sourceBilinearSymbol _ (bilinear e (B.initial (e, [])) _) 0 = 0
  rw [item5_bilinearSymbol_zero]
  exact h0.tsum_eq

end TiltedIsing.Impl.RG.Packet3
