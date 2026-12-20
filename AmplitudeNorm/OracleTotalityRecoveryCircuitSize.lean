import AmplitudeNorm.EncodingCircuit
import PlanarHom.CodecDecodingBounds

/-! Resource bounds for every successfully decoded physical query, including
noncanonical raw bit strings. Width is paid by the explicit input bit list and
gate count by the circuit list delimiters, not by binary width metadata. -/
noncomputable section
namespace AmplitudeNorm.OracleTotalityRecovery
open PlanarHom.Complexity RelationalOracle

theorem mapM_option_length {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons,hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons,hx,ht] at h
      | some zs =>
        have he : y::zs=ys := by simpa [List.mapM_cons,hx,ht] using h
        subst ys
        simp [ih zs ht]

/-- Each decoded product component occupies at most the original word length. -/
theorem prod_decode_component_words {α β : Type} (a : BitEncoding α) (b : BitEncoding β)
    (q : List Bool) (x : α) (y : β) (h : (a.prod b).decode q=some (x,y)) :
    ∃ qa qb : List Bool, a.decode qa=some x ∧ b.decode qb=some y ∧
      qa.length≤q.length ∧ qb.length≤q.length := by
  cases hu : BitEncoding.unframe q with
  | none => simp [BitEncoding.prod,hu] at h
  | some p =>
    rcases p with ⟨qa,qb⟩
    cases ha : a.decode qa with
    | none => simp [BitEncoding.prod,hu,ha] at h
    | some xa =>
      cases hb : b.decode qb with
      | none => simp [BitEncoding.prod,hu,ha,hb] at h
      | some yb =>
        have he : xa=x ∧ yb=y := by simpa [BitEncoding.prod,hu,ha,hb] using h
        rcases he with ⟨rfl,rfl⟩
        refine ⟨qa,qb,ha,hb,?_,?_⟩
        all_goals have hs := BitEncoding.unframe_spec q qa qb hu
        all_goals rw [hs,List.length_append,BitEncoding.frame_length]; omega

/-- The delimiters of the list payload alone pay for the decoded item count. -/
theorem list_decode_count_le_length {α : Type} (e : BitEncoding α)
    (q : List Bool) (xs : List α) (h : e.list.decode q=some xs) : xs.length≤q.length := by
  cases hu : BitEncoding.unframe q with
  | none => simp [BitEncoding.list,hu] at h
  | some p =>
    rcases p with ⟨header,rest⟩
    cases hr : BitEncoding.unframes (Computability.decodeNat header) rest with
    | none => simp [BitEncoding.list,BitEncoding.nat,hu,hr] at h
    | some p =>
      rcases p with ⟨words,tail⟩
      by_cases ht : tail=[]
      · subst tail
        have hm : words.mapM e.decode=some xs := by simpa [BitEncoding.list,BitEncoding.nat,hu,hr] using h
        have hl := mapM_option_length e.decode words xs hm
        obtain ⟨_,hrest⟩ := BitEncoding.unframes_spec _ _ _ _ hr
        have hsource := BitEncoding.unframe_spec q header rest hu
        rw [hsource,hrest]
        simp only [List.append_nil,List.length_append,BitEncoding.frame_length,BitEncoding.frames_length]
        omega
      · simp [BitEncoding.list,BitEncoding.nat,hu,hr,ht] at h

theorem raw_instance_decoded_list_bounds (q : List Bool) (r : RawInstance)
    (h : rawInstanceCodec.decode q=some r) :
    r.2.1.length≤q.length ∧ r.2.2.1.length≤q.length := by
  obtain ⟨qn,qr,hn,hr,hnlen,hrlen⟩ := prod_decode_component_words BitEncoding.nat
    (rawGateCodec.list.prod ((BitEncoding.list BitEncoding.bool).prod (BitEncoding.list BitEncoding.bool)))
    q r.1 r.2 h
  obtain ⟨qc,qio,hc,hio,hclen,hiolen⟩ := prod_decode_component_words rawGateCodec.list
    ((BitEncoding.list BitEncoding.bool).prod (BitEncoding.list BitEncoding.bool)) qr r.2.1 r.2.2 hr
  obtain ⟨qi,qo,hi,ho,hilen,holen⟩ := prod_decode_component_words (BitEncoding.list BitEncoding.bool)
    (BitEncoding.list BitEncoding.bool) qio r.2.2.1 r.2.2.2 hio
  exact ⟨(list_decode_count_le_length rawGateCodec qc r.2.1 hc).trans (hclen.trans hrlen),
    (list_decode_count_le_length BitEncoding.bool qi r.2.2.1 hi).trans (hilen.trans (hiolen.trans hrlen))⟩

/-- Validation ties output width to an explicit input list and preserves the
number of gates. This does not assume the query was a canonical encoding. -/
theorem instanceParse_size (G : Library) (r : RawInstance) (i : Instance G)
    (h : instanceParse G r=some i) :
    i.width=r.1 ∧ i.circuit.length=r.2.1.length ∧ r.2.2.1.length=i.width := by
  cases hc : r.2.1.mapM (gateParse G r.1) with
  | none => simp [instanceParse,hc] at h
  | some circuit =>
    by_cases hx : r.2.2.1.length=r.1
    · by_cases hy : r.2.2.2.length=r.1
      · have he : (⟨r.1,circuit,(fun j => r.2.2.1[j.val]'(by omega)),
            (fun j => r.2.2.2[j.val]'(by omega))⟩ : Instance G)=i := by
          simpa [instanceParse,hc,hx,hy] using h
        subst i
        exact ⟨rfl,mapM_option_length _ _ _ hc,hx⟩
      · simp [instanceParse,hc,hx,hy] at h
    · simp [instanceParse,hc,hx] at h

/-- Exact linear bounds for any successfully decoded physical query. -/
theorem decoded_instance_size_bounds (G : Library) (q : List Bool) (i : Instance G)
    (h : (physicalEncoding G).decode q=some i) :
    i.width≤q.length ∧ i.circuit.length≤q.length := by
  change (rawInstanceCodec.decode q).bind (instanceParse G)=some i at h
  cases hr : rawInstanceCodec.decode q with
  | none => simp [hr] at h
  | some r =>
    have hp : instanceParse G r=some i := by simpa [hr] using h
    have hb := raw_instance_decoded_list_bounds q r hr
    have hi := instanceParse_size G r i hp
    exact ⟨by omega,by omega⟩

theorem decoded_width_le_length (G : Library) (q : List Bool) (i : Instance G)
    (h : (physicalEncoding G).decode q=some i) : i.width≤q.length :=
  (decoded_instance_size_bounds G q i h).1

theorem decoded_circuit_length_le_length (G : Library) (q : List Bool) (i : Instance G)
    (h : (physicalEncoding G).decode q=some i) : i.circuit.length≤q.length :=
  (decoded_instance_size_bounds G q i h).2

end AmplitudeNorm.OracleTotalityRecovery
