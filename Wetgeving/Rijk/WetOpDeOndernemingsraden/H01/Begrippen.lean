import Basis.Verwijzing

/-!
# Wet op de ondernemingsraden, hoofdstuk I (art. 1): wie telt mee?

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>

Bijna elke plicht hangt af van het aantal "in de onderneming werkzame personen". Art. 1 zegt wie daarbij hoort. Of iets een zelfstandige eenheid is
en wie de leiding heeft, is invoer.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-- Art. 1 lid 1 onder c: een organisatorisch verband. -/
@[artikel "1" 1]
structure Verband where
  /-- "in de maatschappij als zelfstandige eenheid optredend" -/
  zelfstandigeEenheid : Bool
  /-- Er wordt arbeid verricht krachtens arbeidsovereenkomst of publiekrechtelijke aanstelling. -/
  arbeidInDienst : Bool
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder c: een onderneming. Winst maken hoeft niet; ook een ministerie kan een onderneming zijn (art. 46d). -/
@[artikel "1" 1]
def Verband.isOnderneming (v : Verband) : Bool := v.zelfstandigeEenheid && v.arbeidInDienst

/-- De zeggenschap van iemand over de arbeid in de onderneming (art. 1 lid 1 onder e). Alleen of samen met anderen maakt niet uit. -/
@[artikel "1" 1]
structure Zeggenschap where
  hoogste : Bool
  rechtstreeks : Bool
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder e: bestuurder. Een aandeelhouder die via het bestuur beslist, heeft geen rechtstreekse zeggenschap. -/
@[artikel "1" 1]
def Zeggenschap.bestuurder (z : Zeggenschap) : Bool := z.hoogste && z.rechtstreeks

/-- Op welke grond iemand in de onderneming werkt (art. 1 lid 2 en 3, 6 lid 4). -/
@[artikel "1" 2, artikel "1" 3, artikel "6" 4]
inductive Band where
  /-- Lid 2 en 3 onder b: arbeidsovereenkomst met, of publiekrechtelijke aanstelling bij, de ondernemer. `bijAnder`: hij werkt feitelijk in een
  onderneming van een andere ondernemer. -/
  | inDienst (bijAnder : Bool)
  /-- Lid 3 onder a: uitzendovereenkomst, "in het kader van werkzaamheden van de onderneming". -/
  | uitzendkracht (maanden : Nat)
  /-- Art. 6 lid 4: anders, bijvoorbeeld als zelfstandige, maar wel regelmatig. `aangemerkt`: ondernemer en ondernemingsraad hebben de groep samen
  aangemerkt, of de kantonrechter besliste zo. -/
  | anders (aangemerkt : Bool)
  deriving DecidableEq, Repr

vereist BurgerlijkWetboek art "7:690" voor Band omdat "art. 1 lid 3 onder a: wat een uitzendovereenkomst is"

/-- Iemand die in een of meer ondernemingen van dezelfde ondernemer werkt. De ondernemingen zijn genummerd. -/
@[artikel "1" 2, artikel "1" 4]
structure Werkende where
  band : Band
  /-- De zeggenschap over de arbeid; een bestuurder telt niet mee (lid 4). -/
  zeggenschap : Zeggenschap := ⟨false, false⟩
  /-- De ondernemingen van deze ondernemer waarin hij werkt; voor wie bij een ander is geplaatst: de onderneming die hem plaatste. -/
  werktIn : List Nat
  /-- De onderneming "van waaruit [zijn] werkzaamheden worden geleid". -/
  geleidVanuit : Nat
  deriving DecidableEq, Repr

/-- Art. 1 lid 3 onder a: na vijftien maanden telt een uitzendkracht mee. -/
@[artikel "1" 3]
def art1_lid3_uitzendmaanden : Nat := 15

/-- Art. 1 lid 2–4 en 6 lid 4: hoort hij bij de "in de onderneming werkzame personen"? -/
@[artikel "1" 2, artikel "1" 3, artikel "1" 4, artikel "6" 4]
def Werkende.werkzaam (w : Werkende) : Bool :=
  !w.zeggenschap.bestuurder && match w.band with
    | .inDienst _ => true
    | .uitzendkracht m => decide (art1_lid3_uitzendmaanden ≤ m)
    | .anders aangemerkt => aangemerkt

/-- Art. 1 lid 2, tweede volzin: in welke onderneming hij meetelt. Wie in meer ondernemingen van dezelfde ondernemer werkt, telt alleen waar hij
leiding krijgt. -/
@[artikel "1" 2]
def Werkende.teltIn (w : Werkende) (onderneming : Nat) : Bool :=
  w.werkzaam && match w.werktIn with
    | [] => false
    | [o] => o == onderneming
    | _ => w.geleidVanuit == onderneming

/-- Het aantal in een onderneming werkzame personen. De wet kijkt daarbij naar hoeveel het er "in de regel" zijn: de lijst is dus de gewone bezetting. -/
@[artikel "1" 2]
def werkzamePersonen (bezetting : List Werkende) (onderneming : Nat) : Nat := (bezetting.filter (·.teltIn onderneming)).length

/-- **Niemand telt bij dezelfde ondernemer twee keer mee**, ook niet wie op drie plaatsen werkt. -/
theorem teltEenKeer (w : Werkende) (a b : Nat) (ha : w.teltIn a = true) (hb : w.teltIn b = true) : a = b := by
  unfold Werkende.teltIn at ha hb
  rcases h : w.werktIn with _ | ⟨o, _ | _⟩ <;> simp_all

/-- **De baas telt niet mee.** Met precies vijftig mensen onder wie de directeur is een ondernemingsraad dus niet verplicht (art. 2). -/
theorem bestuurder_teltNiet (w : Werkende) (h : w.zeggenschap = ⟨true, true⟩) (o : Nat) : w.teltIn o = false := by
  simp [Werkende.teltIn, Werkende.werkzaam, Zeggenschap.bestuurder, h]

/-- **Uitlenen verkleint je onderneming niet.** Wie elders is geplaatst, blijft bij zijn eigen werkgever meetellen, vanaf de eerste dag. Bij de inlener
telt hij als uitzendkracht pas na vijftien maanden. In de tussentijd telt hij dus alleen bij zijn werkgever, daarna bij allebei. -/
theorem uitgeleend_teltDubbel (m o i : Nat) :
    (Werkende.mk (.inDienst true) ⟨false, false⟩ [o] o).teltIn o = true ∧
    ((Werkende.mk (.uitzendkracht m) ⟨false, false⟩ [i] i).teltIn i = true ↔ 15 ≤ m) := by
  simp [Werkende.teltIn, Werkende.werkzaam, Zeggenschap.bestuurder, art1_lid3_uitzendmaanden]
  exact decide_eq_true_iff

/-- Niet elke leidinggevende is bestuurder: wie niet de hoogste zeggenschap heeft, of haar niet rechtstreeks uitoefent, telt gewoon mee. -/
theorem leidinggevende_telt (z : Zeggenschap) (h : z ≠ ⟨true, true⟩) (o : Nat) : (Werkende.mk (.inDienst false) z [o] o).teltIn o = true := by
  obtain ⟨a, b⟩ := z
  cases a <;> cases b <;> simp_all [Werkende.teltIn, Werkende.werkzaam, Zeggenschap.bestuurder]

/-- Een verband waarin alleen vrijwilligers of zelfstandigen werken, is geen onderneming, hoe groot het ook is. -/
theorem zonderDienstverband_geenOnderneming (z : Bool) : (Verband.mk z false).isOnderneming = false := by cases z <;> rfl

/-- Een afdeling die niet zelfstandig naar buiten optreedt, is geen onderneming; een zelfstandige eenheid met personeel wel. -/
theorem onderneming_elkeEis (z a : Bool) : (Verband.mk z a).isOnderneming = true ↔ z = true ∧ a = true := by cases z <;> cases a <;> decide

end Wetgeving.WetOpDeOndernemingsraden
