-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderAnchorId

/-! # Translation covariance of the decoder

Lemma 6.15 [`lem:physical-reconstruction`] ("Assume this decoding is translation covariant") and the proof of Lemma 6.15 [`lem:physical-reconstruction`] ("On the proper lift these are two physical base squares, and moving between them is exactly a physical translation followed by common rerooting").

Let `b` be the black orientation field of a plane matching `M` and `w` a diagonal site.  The decoder reads
only relative data: the records at a site are indexed by the site, and the cube coordinates in a record are
offsets from the reference cube over the site.  Reindexing the sites by `w` (`interfaceJointLimitShift w`)
changes the height of the reference by the constant `φ = H(w)` (`H = matchingHeight M`), so the reference
cube over `s` for the shifted configuration plus the cube vector `T = (w₁ + φ, w₂ + φ, φ)` is the reference
cube over `s + w` for the original (`interfaceDecRefCube_shift`).  Consequently all four decoded fields
of the shifted configuration are the decoded fields of the original configuration translated by `T`
(`interfaceDecode_shift_cube`).  For the interface field one also needs that the anchor of a column is
unique (a graph matching surface): the anchor parameter shifts by `φ`.  When `w` is the anchor of the
physical column `v`, `T = (v₁, v₂, φ(v))` is the cube vector of `interfacePhysicalHistoryShift v`
(`interfaceDecode_shift_anchor`).

* `matchingHeight_translate_normalized`: the height of a translated matching (a public copy of the private
  `matchingHeight_translate_normalized_forPalm` of `Transfer/PhysicalReconstructionPalmGeometry.lean`).
* `interfaceDecode_shift_cube`: deterministic equivariance for a plane matching with graph surface.
* `interfaceDecoderCovariance_of_limit`: `InterfaceDecoderTranslationCovariant` for the actual joint limit.

Source: Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Lemma 6.15 [`lem:physical-reconstruction`].  Lean:
`interfaceDecoderCovariance_of_limit`: for every perturbation `U` there is `β₀` such that for `β ≥ β₀`,
slopes `θ₁, θ₂ > 0`, admissible `Θ` and every stationary mixing local limit `μJ` of the actual joint laws,
`InterfaceDecoderTranslationCovariant μJ interfaceDecode`.  Premises: local convergence and stationary
mixing.  Constants: `β₀` depends on `U` only.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- The height of a translated plane matching (public copy of
`matchingHeight_translate_normalized_forPalm`). -/
theorem matchingHeight_translate_normalized
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (k p : HexCoord) :
    matchingHeight (translatePlaneMatching (-k) M) p =
      matchingHeight M (p + k) - matchingHeight M k := by
  let N := translatePlaneMatching (-k) M
  let f : HexCoord → ℤ := fun q => matchingHeight M (q + k) - matchingHeight M k
  have hzero : f 0 = 0 := by simp [f]
  have he : ∀ q, f (q + (1, 0)) = f q + matchingEastStep N q := by
    intro q
    have hstep : matchingEastStep N q = matchingEastStep M (q + k) := by
      simp [N, translatePlaneMatching, matchingEastStep, translateHex, blackVertex]
      rfl
    have hheight := matchingHeight_east M (q + k)
    have harg : q + (1, 0) + k = (q + k) + (1, 0) := by ext <;> simp <;> ring
    change matchingHeight M (q + (1, 0) + k) - matchingHeight M k =
      (matchingHeight M (q + k) - matchingHeight M k) + matchingEastStep N q
    rw [harg, hheight, hstep]
    ring
  have hn : ∀ q, f (q + (0, 1)) = f q + matchingNorthStep N q := by
    intro q
    have hstep : matchingNorthStep N q = matchingNorthStep M (q + k) := by
      simp [N, translatePlaneMatching, matchingNorthStep, translateHex, whiteVertex]
      rfl
    have hheight := matchingHeight_north M (q + k)
    have harg : q + (0, 1) + k = (q + k) + (0, 1) := by ext <;> simp <;> ring
    change matchingHeight M (q + (0, 1) + k) - matchingHeight M k =
      (matchingHeight M (q + k) - matchingHeight M k) + matchingNorthStep N q
    rw [harg, hheight, hstep]
    ring
  have h := matchingHeight_unique N f he hn p
  change f p = matchingHeight N p + f 0 at h
  rw [hzero, add_zero] at h
  simpa [N, f] using h.symm

/-- The black orientation field of the translated matching is the shifted field. -/
theorem interfaceBlackOrientationField_translate (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (w : ℤ × ℤ) :
    interfaceBlackOrientationField (translatePlaneMatching (-w) M) =
      fun u => interfaceBlackOrientationField M (u + w) := by
  funext u
  simp [interfaceBlackOrientationField, translatePlaneMatching, translateHex, blackVertex]

/-- **The height read from the shifted field**: `H'(p) = H(p + w) - H(w)`. -/
theorem interfaceDecHeight_shift (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (w p : ℤ × ℤ) :
    interfaceDecHeight (fun u => interfaceBlackOrientationField M (u + w)) p =
      interfaceDecHeight (interfaceBlackOrientationField M) (p + w) -
        interfaceDecHeight (interfaceBlackOrientationField M) w := by
  have h1 := interfaceDecHeight_blackOrientationField (translatePlaneMatching (-w) M) p
  have h2 := interfaceDecHeight_blackOrientationField M (p + w)
  have h3 := interfaceDecHeight_blackOrientationField M w
  have h4 := matchingHeight_translate_normalized M w p
  have e := interfaceBlackOrientationField_translate M w
  unfold interfaceBlackOrientationField at e h1 h2 h3 ⊢
  rw [← e, h1, h2, h3, h4]

/-- **The reference cube of the shifted configuration**: translating by `T = (w₁ + φ, w₂ + φ, φ)` gives
the reference cube of the original configuration over the shifted site. -/
theorem interfaceDecRefCube_shift (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (w s : ℤ × ℤ) :
    interfaceDecRefCube (fun u => interfaceBlackOrientationField M (u + w)) s +
        (w.1 + interfaceDecHeight (interfaceBlackOrientationField M) w,
          w.2 + interfaceDecHeight (interfaceBlackOrientationField M) w,
          interfaceDecHeight (interfaceBlackOrientationField M) w) =
      interfaceDecRefCube (interfaceBlackOrientationField M) (s + w) := by
  unfold interfaceDecRefCube diagonalFibrePoint
  rw [interfaceDecHeight_shift]
  ext <;> simp <;> ring

theorem diagProj_add_shift (c : Cube) (w : ℤ × ℤ) (φ : ℤ) :
    diagProj (c + (w.1 + φ, w.2 + φ, φ)) = diagProj c + w := by
  ext <;> simp [diagProj] <;> ring

/-- The lower fields of the shifted configuration are the original ones translated by `T`. -/
theorem interfaceDecode_shift_lower (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (σ : ℤ × ℤ → InterfaceJointLimitSurface) (w : ℤ × ℤ) (b : ℤ × ℤ → InterfaceJointLimitBase)
    (φ : ℤ) (hb : b = interfaceBlackOrientationField M) (hφ : φ = interfaceDecHeight b w)
    (c : Cube) :
    (interfaceDecode (interfaceJointLimitShift w (σ, b))).reference c =
        (interfaceDecode (σ, b)).reference (c + (w.1 + φ, w.2 + φ, φ)) ∧
      (interfaceDecode (interfaceJointLimitShift w (σ, b))).middle c =
        (interfaceDecode (σ, b)).middle (c + (w.1 + φ, w.2 + φ, φ)) ∧
      (interfaceDecode (interfaceJointLimitShift w (σ, b))).sorting c =
        (interfaceDecode (σ, b)).sorting (c + (w.1 + φ, w.2 + φ, φ)) := by
  subst hb
  have hdp := diagProj_add_shift c w φ
  have hrc : interfaceDecRefCube (fun u => interfaceBlackOrientationField M (u + w)) (diagProj c) +
      (w.1 + φ, w.2 + φ, φ) =
      interfaceDecRefCube (interfaceBlackOrientationField M) (diagProj c + w) := by
    rw [hφ]
    exact interfaceDecRefCube_shift M w (diagProj c)
  have href : interfaceDecRef (fun u => interfaceBlackOrientationField M (u + w)) c =
      interfaceDecRef (interfaceBlackOrientationField M) (c + (w.1 + φ, w.2 + φ, φ)) := by
    unfold interfaceDecRef
    rw [hdp, interfaceDecHeight_shift]
    apply Bool.decide_congr
    simp only [Prod.snd_add]
    omega
  have hfirst : InterfaceDecFirst (interfaceJointLimitShift w (σ, interfaceBlackOrientationField M)) c ↔
      InterfaceDecFirst (σ, interfaceBlackOrientationField M) (c + (w.1 + φ, w.2 + φ, φ)) := by
    unfold InterfaceDecFirst interfaceDecGroups
    dsimp only [interfaceJointLimitShift]
    rw [hdp, ← hrc]
    simp only [add_sub_add_right_eq_sub]
  have hsecond : InterfaceDecSecond (interfaceJointLimitShift w (σ, interfaceBlackOrientationField M)) c ↔
      InterfaceDecSecond (σ, interfaceBlackOrientationField M) (c + (w.1 + φ, w.2 + φ, φ)) := by
    unfold InterfaceDecSecond interfaceDecGroups
    dsimp only [interfaceJointLimitShift]
    rw [hdp, ← hrc]
    simp only [add_sub_add_right_eq_sub]
  have hmid : interfaceDecMiddle (interfaceJointLimitShift w (σ, interfaceBlackOrientationField M)) c =
      interfaceDecMiddle (σ, interfaceBlackOrientationField M) (c + (w.1 + φ, w.2 + φ, φ)) := by
    unfold interfaceDecMiddle
    show xor (interfaceDecRef (fun u => interfaceBlackOrientationField M (u + w)) c)
        (decide (InterfaceDecFirst (interfaceJointLimitShift w (σ, interfaceBlackOrientationField M)) c)) =
      xor (interfaceDecRef (interfaceBlackOrientationField M) (c + (w.1 + φ, w.2 + φ, φ)))
        (decide (InterfaceDecFirst (σ, interfaceBlackOrientationField M) (c + (w.1 + φ, w.2 + φ, φ))))
    rw [href, decide_eq_decide.mpr hfirst]
  have hsort : interfaceDecSorting (interfaceJointLimitShift w (σ, interfaceBlackOrientationField M)) c =
      interfaceDecSorting (σ, interfaceBlackOrientationField M) (c + (w.1 + φ, w.2 + φ, φ)) := by
    unfold interfaceDecSorting
    rw [hmid, decide_eq_decide.mpr hsecond]
  exact ⟨href, hmid, hsort⟩

/-! ## The interface field -/

theorem interfaceDecAnchorParam_eq_of_unique (b : ℤ × ℤ → InterfaceJointLimitBase) (v : ℤ × ℤ) (k₀ : ℤ)
    (h0 : InterfaceDecAnchorWitness b v k₀) (hu : ∀ k, InterfaceDecAnchorWitness b v k → k = k₀) :
    interfaceDecAnchorParam b v = k₀ := by
  have hw : ∃ n : ℕ, InterfaceDecAnchorWitness b v (Equiv.intEquivNat.symm n) :=
    ⟨Equiv.intEquivNat k₀, by simpa using h0⟩
  unfold interfaceDecAnchorParam
  rw [dif_pos hw]
  exact hu _ (Nat.find_spec hw)

/-- **The anchor parameter shifts by `φ = H(w)`** under the reindexing by `w` (graph matching surface). -/
theorem interfaceDecAnchorParam_shift (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (w u : ℤ × ℤ) (φ : ℤ)
    (hφ : φ = interfaceDecHeight (interfaceBlackOrientationField M) w) :
    interfaceDecAnchorParam (fun x => interfaceBlackOrientationField M (x + w)) u =
      interfaceDecAnchorParam (interfaceBlackOrientationField M) (u + (w.1 + φ, w.2 + φ)) - φ := by
  have hwit : ∀ k : ℤ, InterfaceDecAnchorWitness (fun x => interfaceBlackOrientationField M (x + w)) u k ↔
      InterfaceDecAnchorWitness (interfaceBlackOrientationField M) (u + (w.1 + φ, w.2 + φ)) (k + φ) := by
    intro k
    unfold InterfaceDecAnchorWitness
    have e : u + (w.1 + φ, w.2 + φ) - (k + φ, k + φ) = (u - (k, k)) + w := by
      ext <;> simp <;> ring
    rw [e, interfaceDecHeight_shift M w]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hpar : interfaceDecAnchorParam (interfaceBlackOrientationField M) (u + (w.1 + φ, w.2 + φ)) =
      TiltedIsing.columnHeight (matchingSurface M) (u + (w.1 + φ, w.2 + φ) + (1, 1)) - 1 :=
    interfaceDecAnchorParam_eq_of_graph M hgraph _
  obtain ⟨k₁, hk₁⟩ : ∃ k : ℤ, InterfaceDecAnchorWitness (interfaceBlackOrientationField M)
      (u + (w.1 + φ, w.2 + φ)) k := interfaceDecAnchorWitness_exists_of_graph M hgraph _
  have hk₁eq : k₁ = TiltedIsing.columnHeight (matchingSurface M) (u + (w.1 + φ, w.2 + φ) + (1, 1)) - 1 :=
    interfaceDecAnchorWitness_unique_of_graph M hgraph _ k₁ hk₁
  have hwp : InterfaceDecAnchorWitness (interfaceBlackOrientationField M) (u + (w.1 + φ, w.2 + φ))
      (interfaceDecAnchorParam (interfaceBlackOrientationField M) (u + (w.1 + φ, w.2 + φ))) := by
    rw [hpar, ← hk₁eq]
    exact hk₁
  apply interfaceDecAnchorParam_eq_of_unique
  · rw [hwit]
    simpa using hwp
  · intro k hk
    have h1 := (hwit k).mp hk
    have h2 : k + φ = TiltedIsing.columnHeight (matchingSurface M) (u + (w.1 + φ, w.2 + φ) + (1, 1)) - 1 :=
      interfaceDecAnchorWitness_unique_of_graph M hgraph _ _ h1
    omega

theorem interfaceDecEntryAux_congr (G : Finset InterfaceJointLimitGroup) (rc rc' : Cube)
    (v v' : ℤ × ℤ) (h : v - (rc.1, rc.2.1) = v' - (rc'.1, rc'.2.1)) :
    interfaceDecEntryAux G rc v = interfaceDecEntryAux G rc' v' := by
  unfold interfaceDecEntryAux
  simp only [h]

/-- **The interface field of the shifted configuration is the translated interface field** (graph matching
surface), in terms of an abstract pair of configurations related by the shift. -/
theorem interfaceDecInterface_shift (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (w : ℤ × ℤ) (φ : ℤ)
    (hφ : φ = interfaceDecHeight (interfaceBlackOrientationField M) w)
    (x' x : InterfaceJointLimitConfiguration)
    (hx1 : x'.1 = fun s => x.1 (s + w)) (hx2' : x'.2 = fun u => interfaceBlackOrientationField M (u + w))
    (hx2 : x.2 = interfaceBlackOrientationField M) (c : Cube)
    (hsort : interfaceDecSorting x' c = interfaceDecSorting x (c + (w.1 + φ, w.2 + φ, φ))) :
    interfaceDecInterface x' c = interfaceDecInterface x (c + (w.1 + φ, w.2 + φ, φ)) := by
  set u : ℤ × ℤ := (c.1, c.2.1) with hu
  have hu' : (((c + (w.1 + φ, w.2 + φ, φ)).1, (c + (w.1 + φ, w.2 + φ, φ)).2.1) : ℤ × ℤ) =
      u + (w.1 + φ, w.2 + φ) := by
    ext <;> simp [hu]
  have hpar := interfaceDecAnchorParam_shift M hgraph w u φ hφ
  rw [← hx2', ← hx2] at hpar
  set kp := interfaceDecAnchorParam x.2 (u + (w.1 + φ, w.2 + φ)) with hkp
  have hsite' : interfaceDecAnchorSite x'.2 u = u - (kp - φ, kp - φ) := by
    unfold interfaceDecAnchorSite
    rw [hpar]
  have hsite : interfaceDecAnchorSite x.2 (u + (w.1 + φ, w.2 + φ)) = (u - (kp - φ, kp - φ)) + w := by
    unfold interfaceDecAnchorSite
    rw [← hkp]
    ext <;> simp <;> ring
  have hG : interfaceDecGroups x'.1 (interfaceDecAnchorSite x'.2 u) =
      interfaceDecGroups x.1 (interfaceDecAnchorSite x.2 (u + (w.1 + φ, w.2 + φ))) := by
    rw [hsite', hsite]
    unfold interfaceDecGroups
    rw [hx1]
  have hrc : interfaceDecRefCube x.2 (interfaceDecAnchorSite x.2 (u + (w.1 + φ, w.2 + φ))) =
      interfaceDecRefCube x'.2 (interfaceDecAnchorSite x'.2 u) + (w.1 + φ, w.2 + φ, φ) := by
    rw [hsite, hsite', hx2, hx2']
    have := interfaceDecRefCube_shift M w (u - (kp - φ, kp - φ))
    rw [← hφ] at this
    exact this.symm
  have hentry : interfaceDecThirdEntry x' u =
      interfaceDecThirdEntry x (u + (w.1 + φ, w.2 + φ)) := by
    rw [interfaceDecThirdEntry_eq_aux, interfaceDecThirdEntry_eq_aux, hG, hrc]
    apply interfaceDecEntryAux_congr
    ext <;> simp [hu] <;> ring
  unfold interfaceDecInterface
  rw [hu', ← hu]
  rw [hentry]
  cases hE : interfaceDecThirdEntry x (u + (w.1 + φ, w.2 + φ)) with
  | none => simpa using hsort
  | some d =>
    simp only [hrc]
    congr 1
    simp only [Prod.snd_add]
    ring_nf

/-- **Deterministic equivariance of the decoder** for the black orientation field of a plane matching with
graph surface: all four decoded fields of the configuration reindexed by `w` are those of the original
translated by the cube vector `T = (w₁ + φ, w₂ + φ, φ)`, `φ = H(w)`. -/
theorem interfaceDecode_shift_cube (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (σ : ℤ × ℤ → InterfaceJointLimitSurface)
    (w : ℤ × ℤ) (φ : ℤ) (hφ : φ = interfaceDecHeight (interfaceBlackOrientationField M) w) (c : Cube) :
    (interfaceDecode (interfaceJointLimitShift w (σ, interfaceBlackOrientationField M))).interface c =
        (interfaceDecode (σ, interfaceBlackOrientationField M)).interface
          (c + (w.1 + φ, w.2 + φ, φ)) ∧
      (interfaceDecode (interfaceJointLimitShift w (σ, interfaceBlackOrientationField M))).sorting c =
        (interfaceDecode (σ, interfaceBlackOrientationField M)).sorting
          (c + (w.1 + φ, w.2 + φ, φ)) ∧
      (interfaceDecode (interfaceJointLimitShift w (σ, interfaceBlackOrientationField M))).middle c =
        (interfaceDecode (σ, interfaceBlackOrientationField M)).middle
          (c + (w.1 + φ, w.2 + φ, φ)) ∧
      (interfaceDecode (interfaceJointLimitShift w (σ, interfaceBlackOrientationField M))).reference c =
        (interfaceDecode (σ, interfaceBlackOrientationField M)).reference
          (c + (w.1 + φ, w.2 + φ, φ)) := by
  obtain ⟨h1, h2, h3⟩ := interfaceDecode_shift_lower M σ w _ φ rfl hφ c
  refine ⟨?_, h3, h2, h1⟩
  exact interfaceDecInterface_shift M hgraph w φ hφ _ _ rfl rfl rfl c h3

/-- **The covariance of the decoder at the anchor of a physical column**: for a plane matching `M` with
graph matching surface and fibre ends and any surface data `σ`, reindexing the sites by the anchor `w` of
the column `v` of the decoded reference (`interfaceColumnAnchorSite`) is the physical translation of the
decoded history followed by common rerooting. -/
theorem interfaceDecode_shift_history (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hends : HasFiberEnds 2 (matchingSurface M)) (σ : ℤ × ℤ → InterfaceJointLimitSurface)
    (v : ℤ × ℤ) :
    interfaceDecode (interfaceJointLimitShift
        (interfaceColumnAnchorSite
          (TiltedIsing.columnHeight (interfaceDecode (σ, interfaceBlackOrientationField M)).reference) v)
        (σ, interfaceBlackOrientationField M)) =
      interfacePhysicalHistoryShift v (interfaceDecode (σ, interfaceBlackOrientationField M)) := by
  have href : (interfaceDecode (σ, interfaceBlackOrientationField M)).reference =
      fun x => matchingSurface M (x + (1, 1, 1)) := by
    funext x
    exact interfaceDecRef_blackOrientationField M x
  have hcol : TiltedIsing.columnHeight (interfaceDecode (σ, interfaceBlackOrientationField M)).reference v =
      TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1 := by
    rw [href, columnHeight_translate_one _ hends v]
  set φ : ℤ := TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1 with hφdef
  have hw : interfaceColumnAnchorSite
      (TiltedIsing.columnHeight (interfaceDecode (σ, interfaceBlackOrientationField M)).reference) v =
        physicalHorizontalAnchor M (v + (1, 1)) := by
    unfold interfaceColumnAnchorSite physicalHorizontalAnchor
    rw [hcol]
    ext <;> simp <;> ring
  rw [hw]
  set w := physicalHorizontalAnchor M (v + (1, 1)) with hwdef
  have hφ : φ = interfaceDecHeight (interfaceBlackOrientationField M) w := by
    have h := physicalHorizontalAnchor_matchingHeight M hgraph (v + (1, 1))
    rw [← hwdef] at h
    unfold interfaceBlackOrientationField
    rw [interfaceDecHeight_blackOrientationField, h]
  have hT : (w.1 + φ, w.2 + φ, φ) = (v.1, v.2, φ) := by
    ext <;> simp [hwdef, physicalHorizontalAnchor, hφdef] <;> ring
  apply interfacePhysicalHistoryEncode_injective
  simp only [interfacePhysicalHistoryEncode, Prod.mk.injEq]
  have hk : TiltedIsing.columnHeight (interfaceDecode (σ, interfaceBlackOrientationField M)).reference v = φ :=
    hcol
  refine ⟨funext fun c => ?_, funext fun c => ?_, funext fun c => ?_, funext fun c => ?_⟩
  · have := (interfaceDecode_shift_cube M hgraph σ w φ hφ c).1
    rw [hT] at this
    unfold interfacePhysicalHistoryShift
    simp only [hk]
    exact this
  · have := (interfaceDecode_shift_cube M hgraph σ w φ hφ c).2.1
    rw [hT] at this
    unfold interfacePhysicalHistoryShift
    simp only [hk]
    exact this
  · have := (interfaceDecode_shift_cube M hgraph σ w φ hφ c).2.2.1
    rw [hT] at this
    unfold interfacePhysicalHistoryShift
    simp only [hk]
    exact this
  · have := (interfaceDecode_shift_cube M hgraph σ w φ hφ c).2.2.2
    rw [hT] at this
    unfold interfacePhysicalHistoryShift
    simp only [hk]
    exact this

/-- **Translation covariance of the decoder, almost surely**, for a measure with valid base field,
stationary and mixing, with positive orientation densities. -/
theorem interfaceDecoderCovariance_ae (μ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2)
    (hstat : InterfaceJointStationaryMixing μ)
    (hpos : ∀ i : Fin 3,
      0 < (μ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i)) :
    ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), ∀ v : ℤ × ℤ,
      c.2 (interfaceColumnAnchorSite (TiltedIsing.columnHeight (interfaceDecode c).reference) v) = 2 ∧
        interfaceDecode (interfaceJointLimitShift
          (interfaceColumnAnchorSite (TiltedIsing.columnHeight (interfaceDecode c).reference) v) c) =
          interfacePhysicalHistoryShift v (interfaceDecode c) := by
  filter_upwards [hvalid, interfaceBase_proper_ae μ hvalid hstat hpos,
    interfaceDecoderAnchor_ae μ hvalid hstat hpos] with c hc hp ha v
  refine ⟨(ha v).2, ?_⟩
  obtain ⟨σ, b⟩ := c
  have e : interfaceBlackOrientationField (interfaceInv b) = b :=
    interfaceBlackOrientationField_interfaceInv hc
  have h := interfaceDecode_shift_history (interfaceInv b) hp.1 (hp.2 2) σ v
  rw [e] at h
  exact h

/-- **`InterfaceDecoderTranslationCovariant` for the actual joint limit** (`PROVEN`): for every perturbation
`U` there is `β₀` such that for `β ≥ β₀`, slopes `θ₁, θ₂ > 0`, every admissible winding sequence and every
stationary mixing local limit `μJ` of the actual joint laws, the decoder `interfaceDecode` is translation
covariant under the horizontal-face-conditioned law. -/
theorem interfaceDecoderCovariance_of_limit {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration))
          (μJ : Measure InterfaceJointLimitConfiguration) →
        InterfaceJointStationaryMixing μJ →
        InterfaceDecoderTranslationCovariant μJ interfaceDecode := by
  obtain ⟨β₀, h⟩ := interfaceLimit_base_hypotheses U
  refine ⟨β₀, fun β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hstat => ?_⟩
  obtain ⟨hvalid, hpos⟩ := h β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv
  have hae := interfaceDecoderCovariance_ae μJ hvalid hstat hpos
  have hc := ProbabilityTheory.cond_absolutelyContinuous
    (μ := (μJ : Measure InterfaceJointLimitConfiguration)) (s := interfaceJointHorizontalFace) hae
  filter_upwards [hc] with x hx v
  exact hx v

end

end TiltedIsing.Impl.Transfer

end
