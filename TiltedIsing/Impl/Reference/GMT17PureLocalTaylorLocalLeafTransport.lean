-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLeafBoundary
public import TiltedIsing.Impl.Reference.GMT17ReferenceDictionary
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
public import TiltedIsing.Impl.RG.JetKernelLocalReadout
public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
import TiltedIsing.Impl.RG.JetKernelFullSubtraction
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # The local leaves on the two momentum charts

Manuscript the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; Lemma 5.23 [`lem:reference-localization-comparison`]. The conserving mode leaves use
the same local symbols as the project subtraction, transported by
the adapted chart. In the GMT positive–negative order a quadratic
has phase `iω`. A quartic has one inverse absolute determinant.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

/-- Local symbols in adapted momentum and in GMT positive–negative
exterior order. The value of a project quadratic includes its
engineering scale. -/
@[expose] noncomputable def localValuesInAdaptedChart (D : AdaptedInfraredCutoffData)
    (s : ℝ) (l : JetLocalCoefficients) : LocalValues where
  nu w :=
    let j := taylorChiralityRank w
    (Complex.I * ((w : ℤ) : ℂ)) * ((s : ℂ) * l.nu j)
  grad w :=
    let j := taylorChiralityRank w
    let slope (q : ℝ × ℝ) := (Complex.I * ((w : ℤ) : ℂ)) *
      (l.slope j 0 * ((D.A.symm q).1 : ℂ) + l.slope j 1 * ((D.A.symm q).2 : ℂ))
    (slope (1, 0), slope (0, 1))
  quartic := (|(LinearMap.det D.A.toLinearEquiv.toLinearMap)⁻¹| : ℝ) * l.quartic

/-- The transported affine quadratic is the actual project local
symbol at the inverse chart momentum, with the ordered phase. -/
theorem quadWeight_localValuesInAdaptedChart (D : AdaptedInfraredCutoffData)
    (s : ℝ) (l : JetLocalCoefficients) (L : ℝ) (m : ℤ × ℤ) (w : ℤˣ) :
    let r := localValuesInAdaptedChart D s l
    let j := taylorChiralityRank w
    quadWeight L r.nu r.grad w m =
      (Complex.I * ((w : ℤ) : ℂ)) *
        (JetKernel.localize D.shell.p s l).symbol 1 (jetQuadraticLabels j)
          (fun _ => D.A.symm (adaptedMode L m)) := by
  intro r j
  let x := adaptedMode L m
  have hx : D.A.symm x =
      x.1 • D.A.symm (1, 0) + x.2 • D.A.symm (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [JetKernel.localize_quadratic_symbol, Fin.sum_univ_two]
  simp [jetMomentumCoordinate]
  change r.nu w + (x.1 : ℂ) * (r.grad w).1 + (x.2 : ℂ) * (r.grad w).2 =
    (Complex.I * ((w : ℤ) : ℂ)) *
      ((s : ℂ) * l.nu j + (l.slope j 0 * ((D.A.symm x).1 : ℂ) +
        l.slope j 1 * ((D.A.symm x).2 : ℂ)))
  rw [hx]
  simp only [r, localValuesInAdaptedChart, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- The actual quadratic subtraction leaf, with its outgoing field
normalization, matches the affine project local symbol on a conserving
boundary of the prescribed chirality. -/
theorem quadraticModeExpansion_normalizedSubtraction_of_adaptedChart
    (D : AdaptedInfraredCutoffData) (s : ℝ) (l : JetLocalCoefficients)
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) (z : ℝ → ℂ)
    (w : ℤˣ) (ext : Fin 2 → Fin (irDim c0 L))
    (hcons : doubledModeMomentum c0 L (ext 0) = doubledModeMomentum c0 L (ext 1))
    (hχ : ∀ j, ((irEquiv c0 L).symm (ext j)).2 = w) :
    let r := localValuesInAdaptedChart D s l
    let j := taylorChiralityRank w
    let x := adaptedMode L ((irEquiv c0 L).symm (ext 0)).1.val
    (L : ℂ)^2 * (quadraticModeExpansion c0 (fun L' => -(1+z L')⁻¹)
        (fun _ => r)).boundaryWeight L w ext =
      (-(1+z L)⁻¹) * ((Complex.I * ((w : ℤ) : ℂ)) *
        (JetKernel.localize D.shell.p s l).symbol 1 (jetQuadraticLabels j)
          (fun _ => D.A.symm x)) := by
  intro r j x
  rw [quadraticModeExpansion_normalizedBoundary_of_conserves c0 hL _ _ w ext hcons, ite_eq_left hχ]
  exact congrArg ((-(1+z L)⁻¹) * ·)
    (quadWeight_localValuesInAdaptedChart D s l L _ w)

/-- The actual quartic subtraction leaf, with the square of the outgoing
field normalization, matches the project local symbol on the
conserving boundary in pair order. -/
theorem quarticModeExpansion_normalizedSubtraction_of_adaptedChart
    (D : AdaptedInfraredCutoffData) (s : ℝ) (l : JetLocalCoefficients)
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) (z : ℝ → ℂ)
    (ext : Fin 4 → Fin (irDim c0 L))
    (hcons : (∑ j, orientedMomentum (![false,true,false,true] j)
      (doubledModeMomentum c0 L (ext j))) = 0)
    (hχ : ∀ j, ((irEquiv c0 L).symm (ext j)).2 = ![1,1,-1,-1] j) :
    let r := localValuesInAdaptedChart D s l
    let J : ℂ := (|(LinearMap.det D.A.toLinearEquiv.toLinearMap)⁻¹| : ℝ)
    let x j := D.A.symm (adaptedMode L ((irEquiv c0 L).symm (ext j)).1.val)
    (L : ℂ)^6 * (quarticModeExpansion c0
        (fun L' => -((1+z L')⁻¹)^2 * r.quartic)).boundaryWeight L () ext =
      -((1+z L)⁻¹)^2 * (J * (JetKernel.localize D.shell.p s l).symbol 3 id x) := by
  intro r J x
  rw [quarticModeExpansion_normalizedBoundary_of_conserves c0 hL _ ext hcons, ite_eq_left hχ,
    JetKernel.localize_quartic_symbol]
  rfl

/-- In the physical momentum carrier, the outgoing symbol has
the same normalization multiplying both the connected coefficient
and the negative local symbol. In particular the factor depends on
the valence of the output and is independent of the Wick pairing. -/
theorem normalizedTrim_symbol_eq_sub_localize_of_finiteAt
    [JetSamplingKernel] (W : RenormalizedQuasiparticleInteraction)
    (D : InfraredShellData) (k : ℕ) (ζ : ℂ)
    {K : JetKernel W.fermiPoint} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (htrim : (K.trim D k).FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hd : JetSamplingKernel.Valid D k) (hR : W.radius ≤ JetSamplingKernel.plateau D k)
    (hsmall : W.radius < Real.pi / 2)
    (n : ℕ) (a : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ)
    (hq : JetPhysicalCarrier W.fermiPoint W.radius a q) :
    let L := JetKernel.localize W.fermiPoint (infraredScale D k)
      (K.localReadout (infraredScale D k))
    ((K.trim D k).normalize ζ).symbol (n+1) a q =
      ζ⁻¹ ^ ((n+2)/2) * (K.symbol (n+1) a q - L.symbol (n+1) a q) := by
  intro L
  have hL : L.FiniteAt κ ρ s :=
    (JetKernel.localize_isOnsite W.fermiPoint (infraredScale D k) _).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt W.fermiPoint (infraredScale D k) _) κ ρ s
  have hπ : W.radius < Real.pi := by linarith [Real.pi_pos]
  have hsub : (K.trim D k).LowEquivalent W.radius (K.add (L.smul (-1))) :=
    hK.trim_subtraction_lowEquivalent W hκ hρ hs D k hd hR hπ
  have hsum := hK.add (hL.smul (-1)) hs.le
  have hsym := (JetKernel.lowEquivalent_iff_symbolEquivalent_of_finiteAt W hsmall
    htrim hsum hκ.le hρ hs).mp hsub (n+1) a q hq
  rw [JetKernel.symbol_normalize, hsym, hK.symbol_add (hL.smul (-1)) hκ.le hρ hs,
    JetKernel.symbol_smul, neg_one_mul, sub_eq_add_neg]

/-- On the common conserving pair, the GMT boundary weight of the
quadratic subtraction is exactly the subtraction in the normalized
 symbol, in the GMT order. -/
theorem normalizedTrim_pair_eq_add_modeSubtraction_of_finiteAt
    [JetSamplingKernel] (W : RenormalizedQuasiparticleInteraction)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (ζ : ℝ → ℂ)
    {K : JetKernel W.fermiPoint} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (htrim : (K.trim D.shell k).FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hd : JetSamplingKernel.Valid D.shell k)
    (hR : W.radius ≤ JetSamplingKernel.plateau D.shell k) (hsmall : W.radius < Real.pi/2)
    (hW : W.fermiPoint = D.shell.p)
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) (w : ℤˣ) (ext : Fin 2 → Fin (irDim c0 L))
    (hcons : doubledModeMomentum c0 L (ext 0) = doubledModeMomentum c0 L (ext 1))
    (hχ : ∀ i, ((irEquiv c0 L).symm (ext i)).2 = w)
    (hq : momentumNorm (D.A.symm (adaptedMode L ((irEquiv c0 L).symm (ext 0)).1.val)) ≤
      W.radius) :
    let l := K.localReadout (infraredScale D.shell k)
    let r := localValuesInAdaptedChart D (infraredScale D.shell k) l
    let q := fun _ : Fin 2 => D.A.symm (adaptedMode L ((irEquiv c0 L).symm (ext 0)).1.val)
    let a := jetQuadraticLabels (taylorChiralityRank w)
    let phase := Complex.I * ((w : ℤ) : ℂ)
    phase * ((K.trim D.shell k).normalize (1+ζ L)).symbol 1 a q =
      (1+ζ L)⁻¹ * (phase * K.symbol 1 a q) +
        (L : ℂ)^2 * (quadraticModeExpansion c0 (fun L' => -(1+ζ L')⁻¹)
          (fun _ => r)).boundaryWeight L w ext := by
  intro l r q a phase
  have hcarrier : JetPhysicalCarrier W.fermiPoint W.radius a q :=
    jetPhysicalCarrier_quadratic _ _ hq
  have h := normalizedTrim_symbol_eq_sub_localize_of_finiteAt W D.shell k (1+ζ L)
    hK htrim hκ hρ hs hd hR hsmall 0 a q hcarrier
  have hb := quadraticModeExpansion_normalizedSubtraction_of_adaptedChart D
    (infraredScale D.shell k) l c0 hL ζ w ext hcons hχ
  change (L : ℂ)^2 * (quadraticModeExpansion c0 (fun L' => -(1+ζ L')⁻¹)
    (fun _ => r)).boundaryWeight L w ext =
      (-(1+ζ L)⁻¹) * (phase *
        (JetKernel.localize D.shell.p (infraredScale D.shell k) l).symbol 1 a q) at hb
  dsimp only at h
  simp only [Nat.zero_add, show (2 : ℕ)/2 = 1 by decide, pow_one] at h
  have hlocal := congrArg
    (fun p => (JetKernel.localize p (infraredScale D.shell k) l).symbol 1 a q) hW
  rw [h,hb,hlocal]
  ring

/-- On the common conserving quartet, the GMT boundary weight of the
quartic subtraction is exactly the subtraction in the normalized
 symbol, with its inverse absolute determinant. -/
theorem normalizedTrim_quartet_eq_add_modeSubtraction_of_finiteAt
    [JetSamplingKernel] (W : RenormalizedQuasiparticleInteraction)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (ζ : ℝ → ℂ)
    {K : JetKernel W.fermiPoint} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (htrim : (K.trim D.shell k).FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hd : JetSamplingKernel.Valid D.shell k)
    (hR : W.radius ≤ JetSamplingKernel.plateau D.shell k) (hsmall : W.radius < Real.pi/2)
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) (ext : Fin 4 → Fin (irDim c0 L))
    (hcons : (∑ j, orientedMomentum (![false,true,false,true] j)
      (doubledModeMomentum c0 L (ext j))) = 0)
    (hχ : ∀ j, ((irEquiv c0 L).symm (ext j)).2 = ![1,1,-1,-1] j)
    (hq : JetPhysicalCarrier W.fermiPoint W.radius id
      (fun i : Fin 4 => D.A.symm (adaptedMode L ((irEquiv c0 L).symm (ext i)).1.val))) :
    let l := K.localReadout (infraredScale D.shell k)
    let r := localValuesInAdaptedChart D (infraredScale D.shell k) l
    let q := fun i : Fin 4 => D.A.symm (adaptedMode L ((irEquiv c0 L).symm (ext i)).1.val)
    let J : ℂ := (|(LinearMap.det D.A.toLinearEquiv.toLinearMap)⁻¹| : ℝ)
    J * ((K.trim D.shell k).normalize (1+ζ L)).symbol 3 id q =
      ((1+ζ L)⁻¹)^2 * (J * K.symbol 3 id q) +
        (L : ℂ)^6 * (quarticModeExpansion c0
          (fun L' => -((1+ζ L')⁻¹)^2 * r.quartic)).boundaryWeight L () ext := by
  intro l r q J
  have h := normalizedTrim_symbol_eq_sub_localize_of_finiteAt W D.shell k (1+ζ L)
    hK htrim hκ hρ hs hd hR hsmall 2 id q hq
  have hb := quarticModeExpansion_normalizedSubtraction_of_adaptedChart D
    (infraredScale D.shell k) l c0 hL ζ ext hcons hχ
  dsimp only at h hb
  rw [h, hb, JetKernel.localize_quartic_symbol, JetKernel.localize_quartic_symbol]
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters
