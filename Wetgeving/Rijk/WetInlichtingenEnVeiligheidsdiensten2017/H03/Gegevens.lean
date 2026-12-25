import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H02.Organisatie
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Bevoegdheden

/-!
# Wiv 2017: algemene regels over het verwerken van gegevens (art. 17–19, 21–25 en 60)

Bron: zie `H01/Begrippen.lean`. Verwijderen en vernietigen (art. 20) staat in `Bewaren.lean`.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Art. 17 en 18 -/

/-- Eisen aan elke verwerking (art. 17 en 18). -/
@[artikel "17", artikel "18"]
structure Verwerkingseisen where
  bepaaldDoel : Bool
  /-- Voor een goede uitvoering van deze wet of de Wet veiligheidsonderzoeken. -/
  noodzakelijk : Bool
  volgensDeWet : Bool
  behoorlijkEnZorgvuldig : Bool
  /-- Lid 3: een aanduiding van de betrouwbaarheid. -/
  betrouwbaarheid : Bool := false
  /-- Lid 3: een verwijzing naar document of bron. -/
  bronvermelding : Bool := false
  deriving DecidableEq, Repr

vereist WetVeiligheidsonderzoeken voor Verwerkingseisen omdat "art. 17 en 18: eisen aan en doel van de verwerking"

@[artikel "17", artikel "18" 1, artikel "18" 2, artikel "18" 3]
def Verwerkingseisen.voldaan (v : Verwerkingseisen) : Bool :=
  v.bepaaldDoel && v.noodzakelijk && v.volgensDeWet && v.behoorlijkEnZorgvuldig && (v.betrouwbaarheid || v.bronvermelding)

/-! ## Art. 19: over wie -/

/-- Art. 19 lid 1 en 2: waarom een persoon in de gegevens van een dienst mag staan. -/
@[artikel "19" 1, artikel "19" 2]
inductive Persoonsgrond where
  /-- AIVD a: gevaar voor de democratische rechtsorde of gewichtige staatsbelangen. -/
  | gevaarRechtsorde
  /-- MIVD a: gevaar voor de krijgsmacht. -/
  | gevaarKrijgsmacht
  | toestemmingVeiligheidsonderzoek
  | onderzoekAndereLanden
  | ingewonnenDoorAndereDienst
  | ondersteuningTaak
  | werkzaamVoorDienst
  | dreigingsanalyse
  | naslag
  /-- MIVD g: onderzoek voor de internationale rechtsorde (art. 10 lid 2 onder a, 2°). -/
  | internationaleRechtsorde
  /-- MIVD i: dreiging tegen iemand of iets bij de krijgsmacht, zonder aanwijzing volgens de Politiewet. -/
  | dreigingKrijgsmachtPersoon
  deriving DecidableEq, Repr

/-- Het onderdeel van art. 19 lid 1 (AIVD) of lid 2 (MIVD). -/
@[artikel "19" 1, artikel "19" 2]
def Persoonsgrond.onderdeel : Dienst → Persoonsgrond → Option Char
  | .aivd, .gevaarRechtsorde | .mivd, .gevaarKrijgsmacht => some 'a'
  | _, .toestemmingVeiligheidsonderzoek => some 'b'
  | _, .onderzoekAndereLanden => some 'c'
  | _, .ingewonnenDoorAndereDienst => some 'd'
  | _, .ondersteuningTaak => some 'e'
  | _, .werkzaamVoorDienst => some 'f'
  | .aivd, .dreigingsanalyse => some 'g'
  | .aivd, .naslag => some 'h'
  | .mivd, .internationaleRechtsorde => some 'g'
  | .mivd, .dreigingsanalyse => some 'h'
  | .mivd, .dreigingKrijgsmachtPersoon => some 'i'
  | .mivd, .naslag => some 'j'
  | _, _ => none

/-- Bijzondere kenmerken van art. 19 lid 3. -/
@[artikel "19" 3]
inductive Kenmerkpersoon where
  | godsdienstOfLevensovertuiging | ras | vakvereniging | gezondheid | seksueelLeven
  /-- Politieke gezindheid staat niet op de lijst. -/
  | politiekeGezindheid
  deriving DecidableEq, Repr

@[artikel "19" 3]
def Kenmerkpersoon.gevoelig (k : Kenmerkpersoon) : Bool := k != .politiekeGezindheid

/-- Een verwerking van persoonsgegevens. -/
@[artikel "19"]
structure Persoonsverwerking where
  dienst : Dienst
  /-- Lid 1 en 2; `none` als er geen grond is. -/
  grond : Option Persoonsgrond
  /-- Lid 5: logisch en onlosmakelijk onderdeel van een bestand van de dienst. -/
  onlosmakelijkInBestand : Bool := false
  kenmerk : Option Kenmerkpersoon := none
  /-- Lid 3: de verwerking gebeurt wegens het kenmerk. -/
  wegensKenmerk : Bool := false
  /-- Lid 4: in aanvulling op andere gegevens. -/
  inAanvulling : Bool := false
  /-- Lid 4: onvermijdelijk voor het doel. -/
  onvermijdelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 19: mag deze verwerking? -/
@[artikel "19" 1, artikel "19" 2, artikel "19" 3, artikel "19" 4, artikel "19" 5]
def Persoonsverwerking.toegestaan (p : Persoonsverwerking) : Bool :=
  (p.grond.any (fun g => (g.onderdeel p.dienst).isSome) || p.onlosmakelijkInBestand) &&
    (!p.kenmerk.any (·.gevoelig) || (!p.wegensKenmerk && p.inAanvulling && p.onvermijdelijk))

/-- **Niemand mag alleen wegens zijn geloof, afkomst of gezondheid in de bestanden staan**, wat de grond ook is. -/
theorem art19_lid3_verbod (p : Persoonsverwerking) (k : Kenmerkpersoon) (hk : p.kenmerk = some k) (hg : k.gevoelig = true)
    (hw : p.wegensKenmerk = true) : p.toegestaan = false := by
  simp [Persoonsverwerking.toegestaan, hk, hg, hw]

/-- **Voor politieke gezindheid geldt dat verbod niet**: art. 19 lid 3 noemt haar niet, anders dan bijvoorbeeld art. 9 AVG.
Wel blijft er een grond uit lid 1 of 2 nodig. -/
theorem art19_politiek :
    (Persoonsverwerking.mk .aivd (some .gevaarRechtsorde) false (some .politiekeGezindheid) true false false).toegestaan = true ∧
      (Persoonsverwerking.mk .aivd none false (some .politiekeGezindheid) true false false).toegestaan = false := by decide

/-- De grond moet bij de eigen dienst horen: gevaar voor de krijgsmacht is geen grond voor de AIVD. -/
theorem art19_eigenDienst : (Persoonsverwerking.mk .aivd
    (some .gevaarKrijgsmacht) false none false false false).toegestaan = false ∧
    (Persoonsverwerking.mk .mivd (some .gevaarKrijgsmacht) false none false false false).toegestaan = true := by decide

/-! ## Art. 21 en 22: archief en gescheiden verwerking -/

/-- Archiefbescheiden van een dienst (art. 21). -/
@[artikel "21"]
structure Archiefstuk where
  opgemaakt : Dag
  /-- Lid 1: de minister stelde, na advies van de archiefbeheerder, vast dat er geen beperking van de openbaarheid nodig is. -/
  geenBeperkingNodig : Bool
  /-- Lid 2: de minister besloot, in overeenstemming met het gevoelen van de ministerraad, de beperking na 75 jaar te laten
  bestaan. -/
  ministerraadHandhaaft : Bool := false
  deriving DecidableEq, Repr

vereist Archiefwet1995 art "12" lid 1 voor Archiefstuk omdat "art. 21 lid 1 wijkt hiervan af"
vereist Archiefwet1995 art "1" voor Archiefstuk omdat "welke archiefbescheiden"

/-- Art. 21 lid 1: overbrengen naar een archiefbewaarplaats kan pas als het stuk ouder is dan twintig jaar en er geen
beperking nodig is. -/
@[artikel "21" 1, artikel "133" 3]
def Archiefstuk.overbrengen (a : Archiefstuk) (dag : Dag) : Bool :=
  decide ((Termijn.jaren 20).eind a.opgemaakt < dag) && a.geenBeperkingNodig

/-- Art. 21 lid 2: na 75 jaar vervallen de beperkingen, tenzij de ministerraad anders wil. -/
@[artikel "21" 2, artikel "133" 3]
def Archiefstuk.beperkingMogelijk (a : Archiefstuk) (dag : Dag) : Bool :=
  !a.geenBeperkingNodig && (decide (dag ≤ (Termijn.jaren 75).eind a.opgemaakt) || a.ministerraadHandhaaft)

/-- Een stuk uit 1945 kan in 2024 geen beperkingen meer hebben zonder besluit in overeenstemming met de ministerraad, een
stuk uit 1950 wel. -/
theorem art21_vijfenzeventig :
    (Archiefstuk.mk (Datum.nr ⟨1945, 6, 1⟩) false false).beperkingMogelijk (Datum.nr ⟨2024, 2, 9⟩) = false ∧
      (Archiefstuk.mk (Datum.nr ⟨1950, 6, 1⟩) false false).beperkingMogelijk (Datum.nr ⟨2024, 2, 9⟩) = true ∧
      (Archiefstuk.mk (Datum.nr ⟨1950, 6, 1⟩) false false).overbrengen (Datum.nr ⟨2024, 2, 9⟩) = false := by decide +kernel

/-- Art. 22 lid 1: welk lid van art. 19 geldt voor politie, marechaussee en anderen die voor een dienst werken. Lid 3–5
gelden altijd. -/
@[artikel "22" 1]
def art22_lid1_lidVanArt19 : Dienst → Nat
  | .aivd => 1
  | .mivd => 2

/-- Art. 22 lid 2: gegevens voor de dienst blijven strikt gescheiden van gegevens voor eigen doelen. -/
@[artikel "22" 1, artikel "22" 2]
def art22_verwerkingInOrde (eisen : Verwerkingseisen) (p : Persoonsverwerking) (gescheiden : Bool) : Bool :=
  eisen.voldaan && p.toegestaan && gescheiden

/-- Een politieambtenaar die de gegevens door elkaar laat lopen, overtreedt de wet, ook als de verwerking zelf in orde is. -/
theorem art22_gescheiden (e : Verwerkingseisen) (p : Persoonsverwerking) : art22_verwerkingInOrde e p false = false := by
  simp [art22_verwerkingInOrde]

/-- Art. 22 lid 3: wie voor de archiefbescheiden zorgt: de minister van de dienst waarvoor wordt gewerkt. -/
@[artikel "22" 3]
def art22_lid3_archiefzorg (d : Dienst) : Minister := d.minister

/-- Voor een marechaussee die voor de AIVD werkt, zorgt BZK en niet Defensie voor het archief. -/
theorem art22_lid3_marechaussee : art22_lid3_archiefzorg .aivd = .binnenlandseZaken ∧
    art22_lid1_lidVanArt19 .aivd ≠ art22_lid1_lidVanArt19 .mivd := by
  decide

/-! ## Art. 23 en 24: zorgplichten -/

/-- De zorgplichten van de hoofden van de diensten. Volgens art. 35 lid 3 en 134 gelden zij ook voor de toetsingscommissie en
de commissie van toezicht. -/
@[artikel "23", artikel "24" 1, artikel "24" 2]
structure Zorgplichten where
  geheimeGegevens : Bool          -- art. 23 onder a
  geheimeBronnen : Bool           -- art. 23 onder b
  veiligheidMedewerkenden : Bool  -- art. 23 onder c
  /-- Art. 24 lid 2 onder a: juistheid, volledigheid en kwaliteit, ook van algoritmen en modellen. -/
  kwaliteit : Bool
  /-- Onder b: beveiliging tegen verlies, aantasting en onbevoegde verwerking. -/
  beveiliging : Bool
  /-- Onder c: aangewezen personen zijn bij uitsluiting bevoegd. -/
  aangewezenPersonen : Bool
  deriving DecidableEq, Repr

@[artikel "23", artikel "24" 1, artikel "24" 2, artikel "35" 3, artikel "134"]
def Zorgplichten.voldaan (z : Zorgplichten) : Bool :=
  z.geheimeGegevens && z.geheimeBronnen && z.veiligheidMedewerkenden && z.kwaliteit && z.beveiliging && z.aangewezenPersonen

/-- Goede beveiliging maakt ondeugdelijke algoritmen niet goed. -/
theorem art24_algoritmen (z : Zorgplichten) (h : z.kwaliteit = false) : z.voldaan = false := by simp [Zorgplichten.voldaan, h]

/-! ## Art. 25: waar gegevens vandaan komen -/

/-- Art. 25: de manieren om gegevens te verzamelen. -/
@[artikel "25" 1, artikel "25" 2]
inductive Verzamelwijze where
  | openBron | rechtOpKennisneming | informant
  | bijzondereBevoegdheid (b : Bevoegdheid)
  | samenwerking
  /-- Lid 2: een andere bron, met gemotiveerd verzoek van het hoofd en toestemming van de minister. -/
  | andereBron (gemotiveerdVerzoek toestemmingMinister : Bool)
  deriving DecidableEq, Repr

/-- Art. 25: is de dienst bevoegd? Lid 1 onder d noemt alleen § 3.2.5. -/
@[artikel "25" 1, artikel "25" 2]
def Verzamelwijze.bevoegd : Verzamelwijze → Bool
  | .bijzondereBevoegdheid b => b.paragraaf == .bijzonder
  | .andereBron verzoek toestemming => verzoek && toestemming
  | _ => true

/-- Maatregelen en rechtspersonen (hoofdstuk 4) zijn geen manier om gegevens te verzamelen. -/
theorem art25_hoofdstuk4 (b : Bevoegdheid) (h : b.paragraaf = .overigeBijzondere) :
    (Verzamelwijze.bijzondereBevoegdheid b).bevoegd = false := by simp [Verzamelwijze.bevoegd, h]

/-! ## Art. 60: data-analyse -/

/-- Art. 60 lid 1: de bestanden waarop data-analyse mag. -/
@[artikel "60" 1]
inductive Analysebestand where
  | eigenBestand | openBron | rechtstreekseToegang | verstrektDoorDerde
  /-- Onderschepte bulk: daarvoor geldt art. 50. -/
  | bulk
  deriving DecidableEq, Repr

/-- Art. 60 lid 2: vormen van data-analyse. -/
@[artikel "60" 2]
inductive Analysevorm where
  | vergelijken | profielen | patronen
  deriving DecidableEq, Repr

/-- Heeft de data-analyse toestemming nodig? Volgens art. 60 niet; voor bulk volgens art. 50 lid 4 wel, als zij personen of
organisaties moet identificeren. -/
@[artikel "50" 4, artikel "60" 1, artikel "60" 2]
def Analysevorm.toestemming (_ : Analysevorm) (bestand : Analysebestand) (identificatie : Bool) : Option Bevoegdheid :=
  if bestand == .bulk && identificatie then some .bulkDataAnalyse else none

/-- **Dezelfde analyse is bij bulk getoetst en bij een gekocht of gekregen bestand vrij.** -/
theorem art60_verschil (v : Analysevorm) :
    (v.toestemming .bulk true).any (·.getoetst) = true ∧ v.toestemming .verstrektDoorDerde true = none := by cases v <;> decide

/-- Art. 60 lid 3: een maatregel tegen een persoon mag niet uitsluitend op een data-analyse berusten. -/
@[artikel "60" 3]
def art60_lid3_maatregelMag (uitkomstAnalyse andereGrond : Bool) : Bool := !uitkomstAnalyse || andereGrond

theorem art60_lid3_nooitAlleen : art60_lid3_maatregelMag true false = false := rfl

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
