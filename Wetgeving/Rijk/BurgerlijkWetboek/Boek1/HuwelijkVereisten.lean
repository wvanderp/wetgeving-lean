import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.CurateleEnGezag
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap

/-!
# Burgerlijk Wetboek Boek 1, titel 5, afdeling 1: wie met wie mag trouwen (art. 1:30–1:42)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

`Huwelijksvoornemen.beletselen` geeft alle beletselen die op een dag bestaan. Stuiting, voltrekking en nietigverklaring rekenen daarmee verder.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een aanstaande echtgenoot. -/
@[artikel "1:31", artikel "1:32", artikel "1:33", artikel "1:37" 1, artikel "1:38", artikel "1:42"]
structure Aanstaande where
  geboren : Datum
  vrouw : Bool := true
  /-- Art. 1:32: door een stoornis niet in staat zijn wil te bepalen of de betekenis van zijn verklaring te begrijpen. -/
  stoornis : Bool := false
  /-- Art. 1:33: al getrouwd. -/
  gehuwd : Bool := false
  /-- Art. 1:42: heeft een geregistreerd partnerschap. Een omzetting (art. 1:80g) is geen nieuw huwelijk naast het partnerschap. -/
  partnerschap : Bool := false
  /-- Onder curatele, met de grond. -/
  curatele : Option Art1_378_Grond := none
  toestemmingCurator : Bool := false
  toestemmingKantonrechter : Bool := false
  deriving DecidableEq, Repr

/-- De beletselen van art. 1:31–1:42. -/
inductive Huwelijksbeletsel where
  | leeftijd
  | stoornis
  | alGehuwd
  | toestemmingCurateleDrankOfDrugs
  | toestemmingCurateleToestand
  /-- Art. 1:41: rechte lijn, broer of zus. -/
  | naasteVerwant
  /-- Art. 1:41a: derde of vierde graad in de zijlijn, zonder beëdigde verklaringen. -/
  | verreVerwant
  | alGeregistreerd
  deriving DecidableEq, Repr

/-- Art. 1:31: achttien jaar. De tekst zegt "een man en een vrouw". `letterlijk` past de eis alleen toe op een paar van verschillend geslacht; dan zou er voor een
paar van gelijk geslacht, dat volgens art. 1:30 ook mag trouwen, geen leeftijd gelden. Het model leest de eis voor iedereen. -/
@[artikel "1:31"]
def art1_31_leeftijd (a b : Aanstaande) (op : Datum) (letterlijk : Bool := false) : Bool :=
  (a.geboren.leeftijdBereikt op 18 && b.geboren.leeftijdBereikt op 18) || (letterlijk && a.vrouw == b.vrouw)

/-- **Letterlijk gelezen stelt de wet geen leeftijd aan twee vrouwen of twee mannen.** Bij de openstelling van het huwelijk in 2001 is art. 1:31 niet
aangepast. -/
theorem art1_31_letterlijk (a b : Aanstaande) (h : a.vrouw = b.vrouw) (op : Datum) : art1_31_leeftijd a b op true = true := by
  simp [art1_31_leeftijd, h]

/-- Art. 1:37 en 1:38: het beletsel uit de curatele. Bij drank- of drugsmisbruik moet de curator instemmen, en kan de kantonrechter dat vervangen (art. 1:37 lid 2);
bij een lichamelijke of geestelijke toestand kan alleen de kantonrechter het. -/
@[artikel "1:37" 1, artikel "1:37" 2, artikel "1:38"]
def Aanstaande.curatelebeletsel (a : Aanstaande) : List Huwelijksbeletsel :=
  match a.curatele with
  | none => []
  | some .drankOfDrugs => if a.toestemmingCurator || a.toestemmingKantonrechter then [] else [.toestemmingCurateleDrankOfDrugs]
  | some .toestand => if a.toestemmingKantonrechter then [] else [.toestemmingCurateleToestand]

/-- Twee mensen die op een dag willen trouwen. Art. 1:30 lid 1: het geslacht telt niet. Lid 2: het gaat alleen om het burgerlijke huwelijk. -/
@[artikel "1:30" 1, artikel "1:30" 2]
structure Huwelijksvoornemen where
  een : Aanstaande
  ander : Aanstaande
  op : Datum
  /-- De naaste verwantschap, van nature of familierechtelijk (`Stamboom.kortste`). -/
  verwantschap : Option Verwantschap := none
  /-- Art. 1:41 lid 2: alleen door adoptie broer of zus. -/
  alleenDoorAdoptie : Bool := false
  /-- Art. 1:41 lid 2: ontheffing van de minister wegens gewichtige redenen. -/
  ontheffing : Bool := false
  /-- Art. 1:41a: allebei beëdigd verklaard dat zij vrij toestemmen. -/
  beedigdeVerklaringen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:41: verboden in de rechte lijn en tussen broers en zussen; alleen voor broers en zussen door adoptie kan ontheffing. -/
@[artikel "1:41" 1, artikel "1:41" 2]
def art1_41_verboden (v : Verwantschap) (alleenDoorAdoptie ontheffing : Bool) : Bool :=
  v.rechteLijn || (v.broerOfZus && !(alleenDoorAdoptie && ontheffing))

/-- Art. 1:41a: oom en nicht, tante en neef (derde graad) en neef en nicht (vierde graad) alleen met twee beëdigde verklaringen. -/
@[artikel "1:41a"]
def art1_41a_verboden (v : Verwantschap) (beedigdeVerklaringen : Bool) : Bool :=
  v.zijlijn && decide (3 ≤ v.graad) && decide (v.graad ≤ 4) && !beedigdeVerklaringen

/-- Alle beletselen tegen dit huwelijk. -/
@[artikel "1:31", artikel "1:32", artikel "1:33", artikel "1:37", artikel "1:38", artikel "1:41", artikel "1:41a", artikel "1:42"]
def Huwelijksvoornemen.beletselen (h : Huwelijksvoornemen) : List Huwelijksbeletsel :=
  (if art1_31_leeftijd h.een h.ander h.op then [] else [.leeftijd]) ++
  (if h.een.stoornis || h.ander.stoornis then [.stoornis] else []) ++
  (if h.een.gehuwd || h.ander.gehuwd then [.alGehuwd] else []) ++
  h.een.curatelebeletsel ++ h.ander.curatelebeletsel ++
  (match h.verwantschap with
    | some v => (if art1_41_verboden v h.alleenDoorAdoptie h.ontheffing then [.naasteVerwant] else []) ++
        (if art1_41a_verboden v h.beedigdeVerklaringen then [.verreVerwant] else [])
    | none => []) ++
  (if h.een.partnerschap || h.ander.partnerschap then [.alGeregistreerd] else [])

/-- Zij mogen trouwen. -/
def Huwelijksvoornemen.magTrouwen (h : Huwelijksvoornemen) : Bool := h.beletselen.isEmpty

/-- **Art. 1:41 en 1:41a overlappen nooit**: een paar valt onder het vaste verbod of onder de eis van een verklaring, niet onder allebei. -/
theorem art1_41_41a_gescheiden (v : Verwantschap) (a o b : Bool) (h : art1_41_verboden v a o = true) : art1_41a_verboden v b = false := by
  obtain ⟨x, y⟩ := v
  rcases x with _ | _ | x <;> rcases y with _ | _ | y <;>
    simp_all [art1_41_verboden, art1_41a_verboden, Verwantschap.rechteLijn, Verwantschap.broerOfZus, Verwantschap.zijlijn, Verwantschap.graad]
  all_goals omega

/-- **Een verklaring helpt nooit tussen broer en zus of ouder en kind**, en een ontheffing nooit in de rechte lijn. -/
theorem art1_41_vast (h : Huwelijksvoornemen) (v : Verwantschap) (hv : h.verwantschap = some v) (hr : v.rechteLijn = true) : h.magTrouwen = false := by
  simp [Huwelijksvoornemen.magTrouwen, Huwelijksvoornemen.beletselen, hv, art1_41_verboden, hr]

/-- Vanaf de vijfde graad is er geen verbod meer, zoals tussen een neef en het kind van zijn nicht. -/
theorem art1_41_vijfde (v : Verwantschap) (z : v.zijlijn = true) (g : 5 ≤ v.graad) (b : Bool) :
    art1_41_verboden v false false = false ∧ art1_41a_verboden v b = false := by
  have hr := v.lijnen (by omega)
  have hb : v.broerOfZus = false := by
    cases h : v.broerOfZus with
    | false => rfl
    | true => have := (v.zijlijn_twee z).2 h; omega
  have h4 : ¬ v.graad ≤ 4 := by omega
  simp [art1_41_verboden, art1_41a_verboden, hr, hb, z, h4]

/-- **Een schoonvader mag met zijn schoondochter trouwen**: aanverwantschap is geen beletsel, want art. 1:41 en 1:41a noemen alleen bloedverwantschap. In
`voorbeeldfamilie` is 8 de gewezen partner van 3, een kind van 1. -/
theorem art1_41_aanverwant :
    voorbeeldfamilie.kortste 1 8 = none ∧ aanverwantschap voorbeeldfamilie [⟨3, 8, true⟩] 1 8 = some ⟨0, 1⟩ ∧
      ({ een := { geboren := ⟨1960, 1, 1⟩ }, ander := { geboren := ⟨1985, 1, 1⟩ }, op := ⟨2024, 2, 9⟩,
         verwantschap := voorbeeldfamilie.kortste 1 8 } : Huwelijksvoornemen).magTrouwen = true := by decide +kernel

/-- Neef en nicht (5 en 6) mogen pas na twee beëdigde verklaringen. -/
theorem art1_41a_neefEnNicht (b : Bool) :
    ({ een := { geboren := ⟨1990, 1, 1⟩ }, ander := { geboren := ⟨1991, 1, 1⟩ }, op := ⟨2024, 2, 9⟩, verwantschap := voorbeeldfamilie.kortste 5 6,
       beedigdeVerklaringen := b } : Huwelijksvoornemen).magTrouwen = b := by cases b <;> decide +kernel

/-! ## Beroep tegen toestemming (art. 1:39) -/

/-- Art. 1:39 lid 1: veertien dagen beroep; zolang wordt de toestemming niet uitgevoerd. -/
@[artikel "1:39" 1]
def art1_39_beroepTot (beschikking : Dag) : Option Dag := AlgemeneTermijnenwet.einddag beschikking (.dagen 14)

/-- Art. 1:39 lid 2: wie in beroep gaat zegt dat de ambtenaar binnen die termijn bij deurwaardersexploot aan. Doet hij dat niet, dan kan hij het huwelijk dat intussen is
gesloten niet meer nietig laten verklaren wegens zijn ontbrekende toestemming. -/
@[artikel "1:39" 2]
def art1_39_lid2_nietigverklaringVerloren (aangezegdBinnenTermijn beschikkingVernietigd alVoltrokken : Bool) : Bool :=
  !aangezegdBinnenTermijn && beschikkingVernietigd && alVoltrokken

end Wetgeving.BurgerlijkWetboek
