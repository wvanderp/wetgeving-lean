import Wetgeving.Rijk.AlgemeneWetOpHetBinnentreden.H01.Binnentreden
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Delicten
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Opsporingsambtenaren

/-!
# Wet op de economische delicten, titel III: de opsporing

Bron: BWBR0002063, toestand van 10 november 2026. Art. 17–26 (art. 22 is vervallen).
-/

namespace Wetgeving.WetEconomischeDelicten

open Wetgeving.WetboekVanStrafvordering (Art141_Functie art141_opsporingsambtenaar)

/-! ## Art. 17 en 23a: de opsporingsambtenaren -/

/-- Art. 23a lid 1: de wetten waarvan de opsporingsambtenaren ook de bevoegdheden van art. 18–23 hebben. -/
@[artikel "23a" 1]
inductive Art23a_Wet where
  | kernenergiewet            -- art. 83
  | natuurbeschermingswet     -- art. 28 lid 1
  | vogelwet1936              -- art. 30 onder 3°
  | wetBedreigdeUitheemseDiersoorten -- art. 8 lid 1
  | wetLuchtvaart             -- art. 11.1
  | wetVervoerGevaarlijkeStoffen -- art. 44
  deriving DecidableEq, Repr

vereist WetLuchtvaart art "11.1" voor Art23a_Wet omdat "lid 1 en 2: de aangewezen ambtenaren"
vereist WetVervoerGevaarlijkeStoffen art "44" voor Art23a_Wet
  omdat "lid 1 en 2: de aangewezen ambtenaren"

/-- Op welke grond iemand economische delicten opspoort. -/
@[artikel "17"]
inductive Opsporingstitel where
  /-- Art. 17 lid 1 onder 1°. De tekst noemt alleen art. 141 Wetboek van Strafvordering, dus geen
  buitengewoon opsporingsambtenaar van art. 142. -/
  | strafvordering (functie : Art141_Functie)
  /-- Onder 2°: aangewezen door de Minister van Justitie en Veiligheid. -/
  | aangewezen (inOvereenstemmingMetAndereMinisters : Bool)
  /-- Onder 3°: ambtenaar van de rijksbelastingdienst, bevoegd inzake douane. -/
  | douane
  /-- Art. 23a: belast met de opsporing volgens een van de genoemde wetten. -/
  | bijzondereWet (w : Art23a_Wet)
  deriving DecidableEq, Repr

/-- Art. 17 lid 1: belast met de opsporing van economische delicten. -/
@[artikel "17" 1]
def art17_lid1_belast : Opsporingstitel → Bool
  | .strafvordering f => art141_opsporingsambtenaar f
  | .aangewezen overeenstemming => overeenstemming
  | .douane => true
  | .bijzondereWet _ => false

/-- Art. 17 lid 2: wie een deel van de economische delicten opspoort, spoort ook die van art. 26, 33 en 34
op. `feiten` geeft de andere delicten waarvoor de aanwijzing geldt. -/
@[artikel "17" 2]
def art17_lid2_magOpsporen (t : Opsporingstitel) (feiten : Categorie → Bool) (c : Categorie) : Bool :=
  art17_lid1_belast t && (c == .art1 .onder5 || feiten c)

/-- Wie met de opsporing is belast, spoort ook de weigering om mee te werken op (art. 26), al is hij maar voor enkele delicten aangewezen. Wie zijn
bevoegdheden alleen aan art. 23a ontleent, spoort volgens dit lid niets op. -/
theorem art17_lid2_weigering (t : Opsporingstitel) (feiten : Categorie → Bool) (w : Art23a_Wet) :
    art17_lid2_magOpsporen t feiten (.art1 .onder5) = art17_lid1_belast t ∧
      ∀ c, art17_lid2_magOpsporen (.bijzondereWet w) feiten c = false := by
  constructor
  · simp [art17_lid2_magOpsporen]
  · intro c; rfl

/-- Art. 17 lid 3: art. 142 leden 2 en 4 Wetboek van Strafvordering geldt voor de aangewezen ambtenaren en
de douane. -/
@[artikel "17" 3]
def art17_lid3_art142Geldt : Opsporingstitel → Bool
  | .aangewezen _ | .douane => true
  | _ => false

/-- Art. 17 lid 3: waarover voor hen bij algemene maatregel van bestuur regels gelden: alles wat art. 142 lid 4 Wetboek van Strafvordering
noemt. -/
@[artikel "17" 3]
def art17_lid3_regels (t : Opsporingstitel) (_ : WetboekVanStrafvordering.Boaregel) : Bool := art17_lid3_art142Geldt t

/-- Art. 17 lid 4: een aanwijzing onder 2° wordt in de Staatscourant meegedeeld. -/
@[artikel "17" 4]
def art17_lid4_mededelingVereist : Opsporingstitel → Bool
  | .aangewezen _ => true
  | _ => false

/-! ## Art. 18–23: de bevoegdheden -/

/-- De bevoegdheden van titel III. -/
inductive Opsporingsbevoegdheid where
  /-- Art. 18: in beslag nemen, en daartoe uitlevering vorderen. `soortgelijkVanOnderneming`: alleen vatbaar
  voor verbeurdverklaring volgens art. 7 onder e. -/
  | inbeslagneming (soortgelijkVanOnderneming : Bool)
  /-- Art. 19: inzage van gegevens en bescheiden, met kopieën. -/
  | inzage
  /-- Art. 20: toegang tot elke plaats. -/
  | toegang
  /-- Art. 21: zaken onderzoeken, opnemen en monsters nemen, ook door verpakkingen te openen. -/
  | zakenOnderzoeken
  /-- Art. 23 lid 1 en 2: vervoermiddelen en hun lading onderzoeken. -/
  | vervoermiddelOnderzoeken
  /-- Art. 23 lid 3: inzage van de voorgeschreven bescheiden van de bestuurder. -/
  | vervoersbescheidenInzien
  /-- Art. 23 lid 4: laten stilhouden en naar een plaats laten overbrengen. -/
  | stilhouden
  deriving DecidableEq, Repr

/-- Eén keer gebruik van een bevoegdheid. -/
structure Opsporingshandeling where
  titel : Opsporingstitel
  bevoegdheid : Opsporingsbevoegdheid
  /-- "in het belang van de opsporing" -/
  belangVanOpsporing : Bool := true
  /-- "voor zover dat redelijkerwijs voor de vervulling van hun taak nodig is" -/
  redelijkerwijsNodig : Bool := true
  /-- Art. 18 lid 2: machtiging van de officier van justitie. -/
  machtigingOfficier : Bool := false
  /-- Art. 23a lid 2: de opsporing betreft de Wet vervoer gevaarlijke stoffen of titel 6.5 Wet luchtvaart. -/
  gevaarlijkeStoffen : Bool := false
  /-- Art. 23a lid 2: een krachtens art. 44 Wet vervoer gevaarlijke stoffen of art. 11.1 Wet luchtvaart
  aangewezen ambtenaar van het ministerie of van het militair Korps controleurs gevaarlijke stoffen. -/
  aangewezenControleurGevaarlijkeStoffen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 23a lid 1: wie de bevoegdheden van art. 18–23 heeft. -/
@[artikel "23a" 1]
def art23a_lid1_heeftBevoegdheden : Opsporingstitel → Bool
  | .bijzondereWet _ => true
  | t => art17_lid1_belast t

/-- Art. 18 lid 2: voor inbeslagneming met het oog op art. 7 onder e is een machtiging nodig. -/
@[artikel "18" 2]
def art18_lid2_machtigingInOrde (h : Opsporingshandeling) : Bool :=
  h.bevoegdheid != .inbeslagneming true || h.machtigingOfficier

/-- Art. 23a lid 2: zaken onderzoeken en monsters nemen (art. 21) bij gevaarlijke stoffen is voorbehouden aan
de aangewezen controleurs. -/
@[artikel "23a" 2]
def art23a_lid2_inOrde (h : Opsporingshandeling) : Bool :=
  !(h.gevaarlijkeStoffen && h.bevoegdheid == .zakenOnderzoeken) || h.aangewezenControleurGevaarlijkeStoffen

/-- Art. 18–23 en 23a: is het gebruik van de bevoegdheid toegestaan? -/
@[artikel "18", artikel "19", artikel "20", artikel "21", artikel "23"]
def Opsporingshandeling.bevoegd (h : Opsporingshandeling) : Bool :=
  art23a_lid1_heeftBevoegdheden h.titel && h.belangVanOpsporing && h.redelijkerwijsNodig &&
    art18_lid2_machtigingInOrde h && art23a_lid2_inOrde h

/-- Soortgelijke goederen van de onderneming in beslag nemen (art. 7 onder e) mag niet zonder
machtiging. -/
theorem art18_lid2_zonderMachtiging (h : Opsporingshandeling) (hb : h.bevoegdheid = .inbeslagneming true)
    (hm : h.machtigingOfficier = false) : h.bevoegd = false := by
  simp [Opsporingshandeling.bevoegd, art18_lid2_machtigingInOrde, hb, hm]

/-- Art. 20 geeft toegang tot "elke plaats", dus ook een woning. Anders dan art. 5:15 Algemene wet
bestuursrecht maakt dit artikel voor de woning geen uitzondering. Zonder toestemming van de bewoner geldt dan de
Algemene wet op het binnentreden: legitimatie, machtiging en tijd. -/
@[artikel "20"]
def art20_toegang (h : Opsporingshandeling)
    (woning : Option (Bool × AlgemeneWetOpHetBinnentreden.Binnentreding)) : Bool :=
  h.bevoegdheid == .toegang && h.bevoegd && match woning with
    | none | some (true, _) => true
    | some (false, b) =>
        AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming { b with bevoegdheid := h.bevoegd }

/-- Een woning in zonder toestemming, machtiging, bijzonder ambt of acuut gevaar mag ook hier niet. -/
theorem art20_woningZonderMachtiging (h : Opsporingshandeling)
    (b : AlgemeneWetOpHetBinnentreden.Binnentreding) (h₁ : b.machtiging = none)
    (h₂ : b.uitgezonderdAmbt = false) (h₃ : b.terstondWegensGevaar = false) :
    art20_toegang h (some (false, b)) = false := by
  simp [art20_toegang, AlgemeneWetOpHetBinnentreden.art2_zonderMachtigingOnrechtmatig, h₁, h₂, h₃]

/-- Art. 19 lid 3 en 21 lid 4: meenemen mag alleen voor korte tijd, als kopiëren of onderzoeken ter plaatse
niet kan, en tegen een schriftelijk bewijs. -/
@[artikel "19" 3, artikel "21" 4]
def art19_21_meenemen (kanTerPlaatse korteTijd schriftelijkBewijs : Bool) : Bool :=
  !kanTerPlaatse && korteTijd && schriftelijkBewijs

/-- Art. 21 lid 3: op verzoek van de belanghebbende komt er zo mogelijk een tweede monster, tenzij een
wettelijk voorschrift anders bepaalt. -/
@[artikel "21" 3]
def art21_lid3_tweedeMonster (verzocht mogelijk andersBepaald : Bool) : Bool :=
  verzocht && mogelijk && !andersBepaald

/-- Art. 21 leden 5 en 6: monsters gaan zo mogelijk terug; de uitslag volgt op verzoek. -/
@[artikel "21"]
structure Art21_Nazorg where
  teruggavePlicht : Bool
  uitslagMeedelen : Bool
  deriving DecidableEq, Repr

@[artikel "21"]
def art21_nazorg (teruggaveMogelijk uitslagVerzocht : Bool) : Art21_Nazorg :=
  ⟨teruggaveMogelijk, uitslagVerzocht⟩

/-- Art. 23 lid 5: de betrokkene betaalt het overbrengen alleen als een strafbaar feit is vastgesteld. -/
@[artikel "23" 5]
def art23_lid5_kostenVoorBetrokkene (strafbaarFeitVastgesteld : Bool) : Bool := strafbaarFeitVastgesteld

/-- Art. 23 lid 6: de bevoegdheden gelden ook tegenover personen die zaken vervoeren. -/
@[artikel "23" 6]
inductive Art23_Adressaat where
  | bestuurder | schipper | vervoerderVanZaken
  deriving DecidableEq, Repr

/-! ## Art. 24: regels en versperringen -/

/-- Een minister die van art. 24 gebruikmaakt. -/
@[artikel "24"]
inductive Art24_Minister where
  | justitie
  /-- Een andere minister "wie het aangaat". -/
  | ander (overlegMetJustitie : Bool)
  deriving DecidableEq, Repr

/-- Art. 24 lid 1: regels over de vordering om stil te houden. Een andere minister overlegt eerst met die van
Justitie. -/
@[artikel "24" 1]
def art24_lid1_magRegelsStellen : Art24_Minister → Bool
  | .justitie => true
  | .ander overleg => overleg

/-- Art. 24 lid 2: versperringen op openbare land- en waterwegen, alleen voor een richtige opsporing. Lid 2
eist geen overleg. -/
@[artikel "24" 2]
def art24_lid2_magVersperren (terVerzekeringVanOpsporing openbareWeg : Bool) (_ : Art24_Minister) : Bool :=
  terVerzekeringVanOpsporing && openbareWeg

/-! ## Art. 24a en 26: medewerking -/

/-- Een vordering van een opsporingsambtenaar aan iemand. -/
structure Vordering where
  /-- Krachtens een voorschrift van deze wet gedaan, bij de uitoefening van de eigen bevoegdheid. -/
  krachtensDezeWet : Bool := true
  redelijkeTermijn : Bool := true
  redelijkerwijsTeVorderen : Bool := true
  /-- Lid 2: geheimhoudingsplicht uit ambt, beroep of wettelijk voorschrift waaruit de weigering volgt. -/
  verschoning : Bool := false
  deriving DecidableEq, Repr

/-- Art. 24a leden 1 en 2: moet iemand meewerken? -/
@[artikel "24a"]
def art24a_medewerkingsplicht (v : Vordering) : Bool :=
  v.krachtensDezeWet && v.redelijkeTermijn && v.redelijkerwijsTeVorderen && !v.verschoning

/-- Art. 24a lid 3: feitelijk optreden op kosten van de overtreder als die plicht wordt geschonden. -/
@[artikel "24a" 3]
def art24a_lid3_feitelijkOptreden (v : Vordering) (nageleefd redelijkerwijsNodig : Bool) : Bool :=
  art24a_medewerkingsplicht v && !nageleefd && redelijkerwijsNodig

/-- Art. 26: opzettelijk niet voldoen aan een vordering is een economisch delict. Het artikel noemt de grenzen
van art. 24a niet. Lezing hier: wie niet hoeft mee te werken, is niet strafbaar. -/
@[artikel "26"]
def art26_delict (v : Vordering) (voldaan opzettelijk : Bool) : Bool :=
  art24a_medewerkingsplicht v && !voldaan && opzettelijk

/-- Art. 26 met art. 1 onder 5° en 2 lid 5: steeds een misdrijf. -/
theorem art26_misdrijf (o k : Bool) : art2_feitsoort Art1_Categorie.onder5 o k = .misdrijf := rfl

/-! ## Art. 25: het Wetboek van Strafvordering -/

/-- Waar een regel over de opsporing staat. -/
inductive Opsporingsregel where
  | dezeWet | wetUitDeLijsten | wetboekVanStrafvordering
  deriving DecidableEq, Repr

/-- Art. 25: het Wetboek van Strafvordering geldt voor zover deze wet of een wet uit art. 1 of 1a er niet van
afwijkt. -/
@[artikel "25"]
def art25_geldendeRegel (dezeWetWijktAf lijstwetWijktAf : Bool) : Opsporingsregel :=
  if dezeWetWijktAf then .dezeWet else if lijstwetWijktAf then .wetUitDeLijsten
  else .wetboekVanStrafvordering

/-- Een douanier mag een lading onderzoeken. Een ambtenaar die gevaarlijke stoffen opspoort zonder aangewezen
controleur te zijn, mag geen monsters nemen, maar wel het vervoermiddel onderzoeken. -/
example :
    ({ titel := .douane, bevoegdheid := .vervoermiddelOnderzoeken } : Opsporingshandeling).bevoegd = true ∧
    ({ titel := .douane, bevoegdheid := .zakenOnderzoeken, gevaarlijkeStoffen := true } :
      Opsporingshandeling).bevoegd = false ∧
    ({ titel := .douane, bevoegdheid := .vervoermiddelOnderzoeken, gevaarlijkeStoffen := true } :
      Opsporingshandeling).bevoegd = true := by decide

end Wetgeving.WetEconomischeDelicten
