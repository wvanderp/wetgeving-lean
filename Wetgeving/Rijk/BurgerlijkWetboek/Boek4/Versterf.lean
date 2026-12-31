import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Algemeen

/-!
# Burgerlijk Wetboek Boek 4, titel 2: erfdelen en plaatsvervulling bij versterf (art. 4:9, 4:11 en 4:12)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Wie er worden geroepen (art. 4:10) staat in `Erfopvolging.lean`. Hier staat hoeveel ieder krijgt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Bestaan (art. 4:9) -/

/-- Hoe het met iemand staat op het ogenblik dat de nalatenschap openvalt (art. 4:9). -/
@[artikel "4:9"]
inductive Bestaan where
  | leeft
  /-- Hij is ook overleden. `volgorde` vergelijkt hem (de eerste) met de erflater (de tweede), zoals in art. 4:2 lid 1. -/
  | overleden (volgorde : Overlijdensvolgorde)
  /-- Verwekt maar nog niet geboren. -/
  | verwekt (vrucht : Vrucht)
  /-- Nog niet verwekt. -/
  | nogNiet
  deriving DecidableEq, Repr

/-- Art. 4:9: bestaat de erfgenaam op het ogenblik van het openvallen? Wie eerder stierf of van wie dat niet te bepalen is (art. 4:2 lid 1), niet. Een kind waarvan de vrouw al zwanger is, geldt als geboren als zijn belang dat vordert,
maar niet als het dood ter wereld komt (art. 1:2). -/
@[artikel "4:9"]
def art4_9_bestaat : Bestaan → Bool
  | .leeft => true
  | .overleden v => v.eersteErftVanTweede
  | .verwekt v => art1_2_alsGeboren v true
  | .nogNiet => false

/-- **Een kind dat na de dood van zijn vader wordt geboren, erft mee**; komt het dood ter wereld of was het nog niet verwekt, dan erft het niet. -/
theorem art4_9_ongeboren : (∀ v, v ≠ .doodGeboren → art4_9_bestaat (.verwekt v) = true) ∧ art4_9_bestaat (.verwekt .doodGeboren) = false ∧ art4_9_bestaat .nogNiet = false := by
  refine ⟨fun v h => ?_, by decide, by decide⟩
  cases v <;> simp_all [art4_9_bestaat, art1_2_alsGeboren]

/-- **Een zoon die vóór zijn vader stierf, erft niet van hem; stierf hij een dag later, dan wel**, en is de volgorde niet te bepalen, dan ook niet. -/
theorem art4_9_overleden (v : Overlijdensvolgorde) : art4_9_bestaat (.overleden v) = true ↔ v = .tweedeEerder := by cases v <;> decide

/-! ## Gelijke delen, halfbroers en het kwart van de ouder (art. 4:11) -/

/-- Iemand die uit eigen hoofde wordt geroepen, of zijn staak. -/
@[artikel "4:11" 1, artikel "4:11" 2]
structure Erfhoofd where
  band : Erfband
  /-- Een halfbroer of halfzus van de erflater. -/
  half : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:11 lid 1 en 2: het gewicht: gelijk, maar een halfbroer of halfzus telt voor de helft. -/
@[artikel "4:11" 1, artikel "4:11" 2]
def Erfhoofd.gewicht (e : Erfhoofd) : Nat := if e.band == .broerOfZus && e.half then 1 else 2

/-- Art. 4:11 lid 1–3: de delen als gewichten; het erfdeel is het gewicht gedeeld door de som. Zou een ouder minder dan een kwart krijgen, dan krijgt elke ouder een kwart en delen de anderen de rest naar hun gewicht (lid 3). -/
@[artikel "4:11" 1, artikel "4:11" 2, artikel "4:11" 3]
def art4_11_gewichten (es : List Erfhoofd) : List Nat :=
  let som := (es.map (·.gewicht)).sum
  let ouders := (es.filter (·.band == .ouder)).length
  let anderen := ((es.filter (·.band != .ouder)).map (·.gewicht)).sum
  if ouders != 0 && decide (8 < som) then es.map fun e => if e.band == .ouder then anderen else e.gewicht * (4 - ouders)
  else es.map (·.gewicht)

/-- Wat ieder van een bedrag krijgt. -/
@[artikel "4:11" 1, artikel "4:11" 2, artikel "4:11" 3]
def art4_11_erfdelen (bedrag : Nat) (es : List Erfhoofd) : List Nat := evenredig bedrag (art4_11_gewichten es)

private theorem som_verhoogd (es : List Erfhoofd) (a b : Nat) :
    (es.map fun e => if e.band == .ouder then a else e.gewicht * b).sum =
      (es.filter (·.band == .ouder)).length * a + ((es.filter (·.band != .ouder)).map (·.gewicht)).sum * b := by
  induction es with
  | nil => simp
  | cons e es ih =>
    by_cases h : e.band = .ouder
    · simp [h, Nat.add_mul] at ih ⊢; omega
    · simp [h, Nat.add_mul] at ih ⊢; omega

/-- **Een ouder krijgt nooit minder dan een kwart**, hoeveel broers en zussen er ook zijn: vier keer zijn gewicht is minstens de som van alle gewichten. Er zijn hoogstens twee ouders. -/
theorem art4_11_kwart (es : List Erfhoofd) (hp : (es.filter (·.band == .ouder)).length ≤ 2) (i : Nat) (hi : i < es.length) (ho : es[i].band = .ouder) :
    (art4_11_gewichten es).sum ≤ 4 * (art4_11_gewichten es)[i]?.getD 0 := by
  have h0 : (es.filter (·.band == .ouder)).length ≠ 0 := by
    intro h
    have : es[i] ∈ es.filter (·.band == .ouder) := List.mem_filter.2 ⟨List.getElem_mem hi, by simp [ho]⟩
    rw [List.length_eq_zero_iff.1 h] at this
    exact absurd this List.not_mem_nil
  by_cases hs : 8 < (es.map (·.gewicht)).sum
  · have e : art4_11_gewichten es = es.map fun e => if e.band == .ouder then ((es.filter (·.band != .ouder)).map (·.gewicht)).sum
        else e.gewicht * (4 - (es.filter (·.band == .ouder)).length) := by simp [art4_11_gewichten, h0, hs]
    rw [e, som_verhoogd]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, ho, beq_self_eq_true, ite_true]
    generalize (es.filter (·.band == .ouder)).length = p at *
    generalize ((es.filter (·.band != .ouder)).map (·.gewicht)).sum = t
    have : p = 1 ∨ p = 2 := by omega
    rcases this with rfl | rfl <;> omega
  · have e : art4_11_gewichten es = es.map (·.gewicht) := by simp [art4_11_gewichten, hs]
    rw [e]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Erfhoofd.gewicht, ho] at hs ⊢
    simp at hs ⊢; omega

/-- **De halfzus krijgt half zoveel als de volle zus.** Twee ouders, een volle zus en een halfzus delen € 700.000: 200, 200, 200 en 100. -/
theorem art4_11_halfzus : art4_11_erfdelen 700000 [⟨.ouder, false⟩, ⟨.ouder, false⟩, ⟨.broerOfZus, false⟩, ⟨.broerOfZus, true⟩] = [200000, 200000, 200000, 100000] := by decide

/-- **Met een moeder en vijf broers krijgt de moeder een kwart en delen de broers de rest**; met drie broers valt er niets bij te passen, want een kwart is dan al haar gewone deel. -/
theorem art4_11_moeder : art4_11_erfdelen 1000 (⟨.ouder, false⟩ :: List.replicate 5 ⟨.broerOfZus, false⟩) = [250, 150, 150, 150, 150, 150] ∧
    art4_11_erfdelen 1000 (⟨.ouder, false⟩ :: List.replicate 3 ⟨.broerOfZus, false⟩) = [250, 250, 250, 250] := by decide

/-- Er wordt nooit meer verdeeld dan er is. -/
theorem art4_11_nietMeer (b : Nat) (es : List Erfhoofd) : (art4_11_erfdelen b es).sum ≤ b := evenredig_nietMeer _ _

/-! ## Plaatsvervulling (art. 4:12) -/

/-- Een kind, broer, zus, grootouder of overgrootouder met zijn afstammelingen (art. 4:12 lid 2). `weg`: waarom hij zelf niet erft; `none` als hij erft. -/
@[artikel "4:12" 1, artikel "4:12" 2]
inductive Stamtak where
  | tak (naam : String) (weg : Option Wegvalgrond) (afstammelingen : List Stamtak)

mutual
/-- Art. 4:12: komt er uit deze tak een erfgenaam, zelf of bij plaatsvervulling? `graad`: de graad van het hoofd van de tak; verder dan de zesde graad erft niemand (lid 3). -/
@[artikel "4:12" 1, artikel "4:12" 3]
def Stamtak.erft (graad : Nat) : Stamtak → Bool
  | .tak _ weg ks => decide (graad ≤ 6) && (weg.isNone || Stamtak.eenErft (graad + 1) ks)
def Stamtak.eenErft (graad : Nat) : List Stamtak → Bool
  | [] => false
  | k :: ks => k.erft graad || Stamtak.eenErft graad ks
end

mutual
/-- Art. 4:12 lid 2: de verdeling van een staak: wie zelf erft, krijgt alles; anders delen zijn takken met een erfgenaam gelijk (art. 4:11 lid 1), en zo verder. Halfbroers binnen een staak zijn hier niet onderscheiden: lid 2 van art. 4:11 kijkt naar de band met de erflater. -/
@[artikel "4:12" 1, artikel "4:12" 2, artikel "4:12" 3]
def Stamtak.verdeel (graad bedrag : Nat) : Stamtak → List (String × Nat)
  | .tak naam weg ks => if 6 < graad then [] else if weg.isNone then [(naam, bedrag)]
    else Stamtak.verdeelOver (graad + 1) (bedrag / (ks.filter (·.erft (graad + 1))).length) ks
def Stamtak.verdeelOver (graad deel : Nat) : List Stamtak → List (String × Nat)
  | [] => []
  | k :: ks => (if k.erft graad then k.verdeel graad deel else []) ++ Stamtak.verdeelOver graad deel ks
end

/-- Een nalatenschap over staken met gelijke delen, zoals kinderen (graad 1). -/
@[artikel "4:12" 2]
def art4_12_staaksgewijs (graad bedrag : Nat) (takken : List Stamtak) : List (String × Nat) :=
  Stamtak.verdeelOver graad (bedrag / (takken.filter (·.erft graad)).length) takken

/-- **Drie kleinkinderen van een overleden zoon delen samen zijn deel**, en krijgen niet ieder evenveel als hun tante. Een overleden dochter zonder kinderen telt niet mee. -/
theorem art4_12_staak :
    art4_12_staaksgewijs 1 600 [.tak "Anna" none [], .tak "Bram" (some .bestaatNietMeer) [.tak "Cas" none [], .tak "Daan" none [], .tak "Eva" none []], .tak "Fien" (some .bestaatNietMeer) []] =
      [("Anna", 300), ("Cas", 100), ("Daan", 100), ("Eva", 100)] := by decide +kernel

/-- **Wie verwerpt of onterfd wordt, geeft zijn deel door aan zijn kinderen.** Elke grond van art. 4:12 lid 1 werkt hetzelfde. -/
theorem art4_12_verwerpen (g : Wegvalgrond) : art4_12_staaksgewijs 1 600 [.tak "Anna" none [], .tak "Bram" (some g) [.tak "Cas" none []]] = [("Anna", 300), ("Cas", 300)] := by
  cases g <;> decide +kernel

/-- **Plaatsvervulling houdt op bij de zesde graad.** Een kleinkind van een oudoom (over de overgrootouders, drie omhoog en drie omlaag) erft nog; diens kind niet meer. -/
theorem art4_12_zesdeGraad : (Verwantschap.mk 3 3).totEnMet 6 = true ∧ (Verwantschap.mk 3 4).totEnMet 6 = false ∧
    (Stamtak.tak "achterneef" none []).erft (Verwantschap.mk 3 3).graad = true ∧
    (Stamtak.tak "achterneef" (some .bestaatNietMeer) [.tak "kind" none []]).erft (Verwantschap.mk 3 3).graad = false := by decide +kernel

/-- Een staak waarin pas de afstammeling `n` geboorten verder nog leeft. -/
def Stamtak.keten : Nat → Stamtak
  | 0 => .tak "erfgenaam" none []
  | n + 1 => .tak "overleden" (some .bestaatNietMeer) [Stamtak.keten n]

/-- **Of een staak in aanmerking komt (art. 4:10) en of er iemand uit erft (art. 4:12), is dezelfde vraag**: voor elke band met plaatsvervulling en elke afstand tot zeven geboorten, dus ook voorbij de zesde graad. -/
theorem art4_12_zoalsArt10 : ∀ b ∈ [Erfband.kind, .broerOfZus, .grootouder, .overgrootouder], ∀ n ∈ [1, 2, 3, 4, 5, 6, 7],
    ({ band := b, weg := some .bestaatNietMeer, afstammeling := some n } : Erfkandidaat).komtInAanmerking = (Stamtak.keten n).erft b.graad := by decide +kernel

/-- Wie in de zesde graad bestaat, krijgt nog het hele deel van zijn staak. -/
theorem art4_12_zesdeGraad_deel : art4_12_staaksgewijs 5 600 [.tak "oom" (some .bestaatNietMeer) [.tak "neef" none []]] = [("neef", 600)] ∧
    art4_12_staaksgewijs 5 600 [.tak "oom" (some .bestaatNietMeer) [.tak "neef" (some .bestaatNietMeer) [.tak "kind" none []]]] = [] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
