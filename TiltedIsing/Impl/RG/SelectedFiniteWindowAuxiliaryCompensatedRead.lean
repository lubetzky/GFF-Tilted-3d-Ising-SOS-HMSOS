-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstKineticComparison
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCompensation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedPrepared
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLiftReadout
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.NativeSuccessorRooted

/-! # Signed reconstruction by compensated auxiliary words -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem auxiliarySeedCoeff_zeroOrder (w : Window) (B : ℝ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B))) :
    seedCoeff w B 0 u = 0 := by
  have h {f : ℕ} (β : Fin f → Bool × Bool) (o : Slots f 0) :
      (lift w 0 Fin.elim0 β o).plane = 0 := by
    unfold lift
    simp [ordered_no_vertices, referenceUV_symmetrizeCoefficient,
      referenceUV_wrappedCoefficientReanchor, treeLift]
  simp [seedCoeff,h]

private theorem auxiliaryPositiveBareWord_sum_coord
    (w : Window) (hL : 1 ≤ w.L) (B : {B : ℝ // 0 < B}) (g : ℝ) (z : ℂ)
    (k n : ℕ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B.val)))
    (hk : 2*(k+1) = u.card)
    [Fact (0 < packet7InitialRadius w.D/2*B.val)] :
    let c := packet7InitialRadius w.D
    let T := c/2*B.val
    let Q := packet7C3Parameters w.D
    let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
    (∑ β : Fin (2*(k+1)) → Bool × Bool,
      (basis _).coord u (nativeSuccessorPairedJetWord c B.val T a β (fun _ => [])
        (auxiliaryCompensatedMeasure w g T z (.inl ⟨k,(n,β)⟩)))) =
      ((1+z)⁻¹)^(u.card/2) * ((g : ℂ)^(n+1) * seedCoeff w B.val (n+1) u) := by
  classical
  intro c T Q a
  let s := c/2
  have hs : 0 < s := packet7InitialRadius_half_pos w.D
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos (pow_pos hs _) Q.sqrtDisc_pos)).ne')
  have hu : u.Nonempty := Finset.card_pos.mp (by omega)
  have he : Even u.card := hk ▸ even_two_mul _
  let price {f : ℕ} (β : Fin f → Bool × Bool) :=
    ∏ i, ((s : ℂ)^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹)
  let μ {f : ℕ} (hf : 0 < f) (β : Fin f → Bool × Bool) :=
    (lift w (n+1) Fin.elim0 β (.inl ⟨0,hf⟩)).plane.map (fun x => s • x)
  have hRead (f : ℕ) (hf : 0 < f) (hf' : f = u.card) :
      seedCoeff w B.val (n+1) u = ((s : ℂ)^2)⁻¹ *
        ∑ β : Fin f → Bool × Bool, (price β)⁻¹ *
          nativeSuccessorPairedJetCoord c B.val T a u β (fun _ => []) (μ hf β) := by
    subst f
    exact finiteWindow_seedCoeff_eq_nativePairedWords w hL B.val s B.property hs a ha
      (n+1) u hu he
  rw [hRead (2*(k+1)) (by omega) hk, ← hk, Nat.mul_div_cancel_left _ (by decide)]
  simp only [auxiliaryCompensatedMeasure, auxiliaryPositiveBareWordFactor, c, s,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  let o : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
  let : Nonempty (Slots (2*(k+1)) 0) := ⟨o⟩
  let U := (lift w (n+1) Fin.elim0 β o).plane
  have hOne (x : Pos (2*(k+1)) 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • x) = 1 := by
    simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, referenceUV_steinerWeight]
  letI : IsFiniteMeasure U.variation := ⟨by
    simpa only [U,hOne,lintegral_one] using
      finiteWindowLift_planarSteinerMass_lt_top w (n+1) hL (even_two_mul _) 0 0 Fin.elim0 β o⟩
  letI : IsFiniteMeasure ((μ (by omega : 0 < 2*(k+1)) β).variation) :=
    isFiniteMeasure_of_le _ (VectorMeasure.variation_map_le (μ := U))
  change (basis _).coord u (nativeSuccessorPairedJetWord c B.val T a β (fun _ => [])
    ((((((s : ℂ)^2)⁻¹ * (price β)⁻¹) * ((1+z)⁻¹)^(k+1)) * ((g : ℂ)^(n+1))) •
      μ (by omega) β)) = _
  rw [auxiliaryEvenWord_smul (even_two_mul _),map_smul,smul_eq_mul,coord_nativeSuccessorPairedJetWord]
  ring

private theorem auxiliaryCompensatedWord_tsum_split
    (F : AuxiliaryCompensatedWord → ℂ) (hF : Summable F) :
    (∑' q, F q) = (∑' q, F (.inl q)) + ∑ v : ℤˣ, F (.inr v) := by
  let K (v : ℤˣ) := F (.inr v)
  have hK : Summable K := Summable.of_finite
  let O := Σ k : ℕ, ℕ × (Fin (2*(k+1)) → Bool × Bool)
  let X (q : O) := F (.inl q)
  have hX : Summable X := hF.comp_injective Sum.inl_injective
  calc
    _ = (∑' q, X q) + ∑' v, K v := hX.tsum_sum hK
    _ = _ := by rw [tsum_fintype (f := K)]

/-- The actual prepared auxiliary seed has a signed coordinate series over
the same compensated words used by the common kinetic tuple envelope. -/
theorem finiteWindow_auxiliaryCompensatedWord_coord_hasSum_of_mass
    (w : Window) (hL : 1 ≤ w.L) :
    ∀ (g : ℝ) (B : {B : ℝ // 0 < B}),
      let c := packet7InitialRadius w.D
      let T := c/2*B.val
      let Q := packet7C3Parameters w.D
      let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
      let z := zAt w g 0
      let U := auxiliaryCompensatedMeasure w g T z
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) B.property⟩
      let Y q := nativeSuccessorPairedJetWord c B.val T a (auxiliaryCompensatedColors q) (fun _ => []) (U q)
      (∑' q, (U q).variation univ) < ⊤ →
        ∀ u, HasSum (fun q => (basis _).coord u (Y q))
          ((basis _).coord u (gmt20NativeShellInput Q c B.val z (ordinary w g 0 B.val))) := by
  classical
  intro g B c T Q a z U Y hMass u
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) B.property⟩
  let b := basis (irDim c B.val)
  let F q := b.coord u (Y q)
  letI : ∀ q, IsFiniteMeasure (U q).variation := fun q =>
    ⟨(ENNReal.le_tsum (f := fun q => (U q).variation univ) q).trans_lt hMass⟩
  have hNative q : Y q = nativeCenteredPairedWord c B.val T a (auxiliaryCompensatedColors q) (U q) :=
    nativeOrdinaryPairedJetWord_nil c B.val T a _ _
  obtain ⟨M,hM,hB⟩ := nativeCenteredPairedWord_coord_le_variation c B.val T a u
  have hSummable : Summable F := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    apply ne_of_lt
    simp only [F,hNative]
    refine (ENNReal.tsum_le_tsum fun q => hB (auxiliaryCompensatedColors q) (U q)).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hM hMass
  have hOff (q : AuxiliaryCompensatedWord) (hq : auxiliaryCompensatedDegree q ≠ u.card) : F q = 0 := by
    simp only [F,hNative,b,nativeCenteredPairedWord_coord,dite_eq_right hq]
  let S (n : ℕ) := ((1+z)⁻¹)^(u.card/2) * ((g : ℂ)^(n+1) * seedCoeff w B.val (n+1) u)
  let O := Σ k : ℕ, ℕ × (Fin (2*(k+1)) → Bool × Bool)
  let X (l : O) := F (.inl l)
  have hX : Summable X := hSummable.comp_injective Sum.inl_injective
  have hOrdinary : Summable S ∧ (∑' l, X l) = ∑' n, S n := by
    by_cases hk : ∃ k : ℕ, 2*(k+1) = u.card
    · obtain ⟨k,hk⟩ := hk
      have hS (n : ℕ) : (∑ β, X ⟨k,(n,β)⟩) = S n :=
        auxiliaryPositiveBareWord_sum_coord w hL B g z k n u hk
      have hSum (J : Finset (Fin (2*(k+1)) → Bool × Bool)) :
          Summable (fun n : ℕ => ∑ β ∈ J, X ⟨k,(n,β)⟩) := by
        induction J using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using (summable_zero : Summable (fun _ : ℕ => (0 : ℂ)))
        | insert β J hβ ih =>
          simp only [Finset.sum_insert hβ]
          have hInj : Function.Injective (fun n : ℕ => (n,β)) :=
            fun _ _ he => congrArg Prod.fst he
          exact ((hX.sigma_factor k).comp_injective hInj).add ih
      refine ⟨(hSum Finset.univ).congr hS,?_⟩
      rw [hX.tsum_sigma,tsum_eq_single k]
      · rw [(hX.sigma_factor k).tsum_prod' (fun _ => Summable.of_finite)]
        simp only [tsum_fintype]
        refine tsum_congr fun n => ?_
        exact auxiliaryPositiveBareWord_sum_coord w hL B g z k n u hk
      · intro d hd
        have hNe : 2*(d+1) ≠ u.card := by omega
        have hZ (q : ℕ × (Fin (2*(d+1)) → Bool × Bool)) : X ⟨d,q⟩ = 0 :=
          hOff (.inl ⟨d,q⟩) hNe
        simp only [hZ,tsum_zero]
    · have hZ (k : ℕ) (q : ℕ × (Fin (2*(k+1)) → Bool × Bool)) : X ⟨k,q⟩ = 0 :=
        hOff (.inl ⟨k,q⟩) (fun h => hk ⟨k,h⟩)
      have hSeedZero (n : ℕ) : seedCoeff w B.val (n+1) u = 0 := by
        by_cases hu : u.card = 0
        · simp [seedCoeff, hu]
        · apply finiteWindowSeedCoeff_eq_zero_of_odd
          apply Nat.not_even_iff_odd.mp
          rintro ⟨d,hd⟩
          exact hk ⟨d-1,by omega⟩
      have hS : S = 0 := funext fun n => by simp only [S,hSeedZero,mul_zero,Pi.zero_apply]
      refine ⟨hS.symm ▸ summable_zero,?_⟩
      rw [hX.tsum_sigma,hS]
      simp only [hZ,tsum_zero,Pi.zero_apply]
  have hSeed : HasSum S (b.coord u (rescaleEven (1+z)⁻¹ (ordinary w g 0 B.val))) := by
    have hAll : HasSum (fun n : ℕ => (1+z)⁻¹^(u.card/2) * ((g : ℂ)^n * seedCoeff w B.val n u))
        (∑' n, S n) := by
      apply (hasSum_nat_add_iff' 1).mp
      rw [show (∑ i ∈ Finset.range 1, (1+z)⁻¹^(u.card/2) *
        ((g : ℂ)^i * seedCoeff w B.val i u)) = 0 by simp [auxiliarySeedCoeff_zeroOrder], sub_zero]
      exact hOrdinary.1.hasSum
    have hCoord : b.coord u (ordinary w g 0 B.val) =
        ∑' r, (g : ℂ)^r * seedCoeff w B.val r u := by
      let A (r : Finset (Fin (4*irDim c B.val))) := ∑' p, (g : ℂ)^p * seedCoeff w B.val p r
      change b.repr (∑ r, A r • b r) u = A u
      exact congrFun (b.repr_sum_self A) u
    rw [coord_rescaleEven,hCoord,← tsum_mul_left,hAll.tsum_eq]
    exact hOrdinary.1.hasSum
  let K := localQuadratic c B.val (fun _ => 0) (fun v =>
    (z * Complex.I * Q.sqrtDisc, -z * ((v : ℤ) : ℂ) * Q.sqrtDisc))
  have hK : (∑ v : ℤˣ, F (.inr v)) = b.coord u (rescaleEven (1+z)⁻¹ (-K)) := by
    rw [nativeCenteredC3KineticCoefficient_auxiliarySubtraction_eq_positionMeasures Q
      (show 0 < c from by linarith [packet7InitialRadius_half_pos w.D]) B.property z, map_sum]
    rfl
  have hSplit : (∑' q, F q) = (∑' l, X l) + ∑ v : ℤˣ, F (.inr v) :=
    auxiliaryCompensatedWord_tsum_split F hSummable
  have hEq : (∑' q, F q) = b.coord u (gmt20NativeShellInput Q c B.val z (ordinary w g 0 B.val)) := by
    rw [hSplit,hOrdinary.2,hSeed.tsum_eq,hK]
    change _ = b.coord u (rescaleEven (1+z)⁻¹ (ordinary w g 0 B.val - K))
    simp only [sub_eq_add_neg,map_add]
  exact hEq ▸ hSummable.hasSum

/-- The compensated word tuples sum to the undivided first kinetic
logarithmic order, with one factorial for the connected order. -/
theorem finiteWindowFirstKineticOrder_hasSum_compensatedWords
    (w : Window) (hL : 1 ≤ w.L) (g : ℝ) (B : {B : ℝ // 0 < B}) (r : ℕ) :
    let c := packet7InitialRadius w.D
    let T := c/2*B.val
    let z := zAt w g 0
    let U := auxiliaryCompensatedMeasure w g T z
    (∑' q, (U q).variation univ) < ⊤ →
    HasSum (fun p : Fin (r+1) → AuxiliaryCompensatedWord =>
      selectedAuxiliaryBareWordKineticRead w.D B z
        (fun k => auxiliaryCompensatedColors (p k)) (fun k => U (p k)))
      (finiteWindowFirstKineticOrder w g B.val r) := by
  intro c T z U hMass
  let Q := packet7C3Parameters w.D
  let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) B.property⟩
  let Y q := nativeSuccessorPairedJetWord c B.val T a (auxiliaryCompensatedColors q) (fun _ => []) (U q)
  let X := gmt20NativeShellInput Q c B.val z (ordinary w g 0 B.val)
  let F := centeredCumulantTest (n := r+1) (Matrix.diagonal (Q.shellCovariance c B.val 0 z))
    (nativeKineticTestTwo c B.val)
  have hx (u : Finset (Fin (4*irDim c B.val))) :
      HasSum (fun q => (basis _).coord u (Y q)) ((basis _).coord u X) :=
    finiteWindow_auxiliaryCompensatedWord_coord_hasSum_of_mass w hL g B hMass u
  have h := (hasSum_basis_multilinear_of_slotCoordinates (basis (irDim c B.val)) F
    (fun _ => Y) (fun _ => X) (fun _ u => (hx u).summable.norm) (fun _ u => hx u)).mul_left
      (((r+1).factorial : ℂ)⁻¹)
  have hEq : finiteWindowFirstKineticOrder w g B.val r =
      ((r+1).factorial : ℂ)⁻¹ * F (fun _ => X) := by
    change nativeKineticTestTwo c B.val
      (stepLogCoefficient (Q.shellCovariance c B.val 0 z) (substitute X) (r+1)) = _
    rw [stepLogCoefficient_eq_cumulant,map_smul,map_smul,smul_eq_mul]
    simp only [F,centeredCumulantTest_apply]
  rw [hEq]
  simpa only [F,centeredCumulantTest_apply,selectedAuxiliaryBareWordKineticRead,c,T,z,U,Y,a,Q] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
