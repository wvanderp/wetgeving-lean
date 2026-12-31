import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Bestuursdwang
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.Gemeentewet.H15.Invordering
import Wetgeving.Rijk.Waterschapswet.H18.Heffing

/-!
# Waterschapswet, hoofdstuk XVIII: invordering (art. 138–147)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Art. 137 is vervallen.
-/

namespace Wetgeving.Waterschapswet

/-- Art. 138 lid 1: artikelen van de Invorderingswet 1990 die niet gelden. -/
@[artikel "138" 1]
def art138_buitenToepassing : List String := ["5", "7c", "20", "21", "59", "62", "69"]

/-- Art. 138 lid 1: geldt dit lid van de Invorderingswet 1990? Bij heffing op andere wijze valt ook art. 8 lid 1 weg. -/
@[artikel "138" 1]
def invorderingswetGeldt (w : Gemeentewet.Heffingswijze) (artikel : String) (lid : Nat) : Bool := !art138_buitenToepassing.contains artikel && !(w == .andere && artikel == "8" && lid == 1)

/-- **Gedupeerden van de toeslagenaffaire krijgen hun waterschapsbelasting kwijt, zoals bij de gemeente**: art. 26a Invorderingswet 1990 geldt, en art. 144 lid 1 noemt het. En de Waterschapswet laat zien wat art. 249 Gemeentewet met "2159" bedoelt: 21 en 59. -/
theorem art138_alsGemeentewet : art138_buitenToepassing = Gemeentewet.art249_buitenToepassing ∧ invorderingswetGeldt .aanslag "26a" 1 = true ∧ invorderingswetGeldt .aanslag "7c" 1 = false ∧ invorderingswetGeldt .andere "8" 1 = false ∧ invorderingswetGeldt .aanslag "8" 1 = true ∧
    invorderingswetGeldt .andere "8" 2 = true ∧ (art126a_terugTeHalen .invorderingswet1990).all (fun a => art138_buitenToepassing.contains a.1) = true := by decide

/-- Art. 138 lid 2: kan een andere ambtenaar mede met de invordering worden belast? Alleen bij heffing op andere wijze, en als de verordening het bepaalt. -/
@[artikel "138" 2]
def art138_lid2_andereAmbtenaar (w : Gemeentewet.Heffingswijze) (inVerordening : Bool) : Bool := w == .andere && inVerordening

theorem art138_lid2_kaartjes (v : Bool) : art138_lid2_andereAmbtenaar .andere v = v ∧ art138_lid2_andereAmbtenaar .aanslag v = false := by cases v <;> decide

/-- Art. 138 lid 3: gaat de waterschapsbelasting op een onroerende zaak, geheven van de eigenaar of beperkt gerechtigde, voor deze vordering? Boven hypotheek en alle andere voorrechten, behalve dat van art. 3:288 onder a BW (de aanvraag van het faillissement) en dat
van art. 3:284 BW voor kosten tot behoud die na de vaststelling van de aanslag (`aanslag`) zijn gemaakt. Een retentierecht is geen voorrecht; daarover zegt het lid niets. -/
@[artikel "138" 3]
def art138_lid3_gaatVoor (v : BurgerlijkWetboek.Voorranggrond) (aanslag : Dag) : Bool :=
  match v with
  | .kostenBehoud gemaaktOp => !decide (aanslag < gemaaktOp)
  | .algemeenVoorrecht plaats => some plaats != BurgerlijkWetboek.AlgemeenVoorrecht.aanvraagFaillissement.plaats
  | .retentie _ => false
  | .bearbeiding _ | .bijdragen _ | .opVerzekering _ | .bijzonderVoorrecht _ | .pandOfHypotheek _ | .geen => true

/-- **Het waterschap gaat voor de bank.** Normaal gaat een hypotheek voor een voorrecht (art. 3:279 BW); deze wet draait dat om. Wie de zaak na de aanslag van de ondergang redde, gaat weer voor het waterschap. Wie dat op of voor de dag van de aanslag deed, niet. Ook loon, alimentatie, de aannemer en de vereniging van eigenaars moeten wachten. -/
theorem art138_lid3_voorBank (n d : Dag) (z : BurgerlijkWetboek.Zekerheidsrecht) (r : BurgerlijkWetboek.Retentie) : art138_lid3_gaatVoor (.pandOfHypotheek z) n = true ∧ (BurgerlijkWetboek.Voorranggrond.pandOfHypotheek z).gaatVoor (.bijzonderVoorrecht d) = true ∧ art138_lid3_gaatVoor (.kostenBehoud (n + 1)) n = false ∧ art138_lid3_gaatVoor (.kostenBehoud n) n = true ∧
    [BurgerlijkWetboek.Voorranggrond.bearbeiding d, .bijdragen d, .bijzonderVoorrecht d, .geen].all (art138_lid3_gaatVoor · n) = true ∧
    art138_lid3_gaatVoor (.algemeenVoorrecht 0) n = false ∧ [1, 2, 3, 4, 5].all (fun p => art138_lid3_gaatVoor (.algemeenVoorrecht p) n) = true ∧ art138_lid3_gaatVoor (.retentie r) n = false := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> simp [art138_lid3_gaatVoor]

/-- Art. 139 lid 1: de laatste betaaldag: die van de verordening, of anders zes weken na de dagtekening (art. 9 Invorderingswet 1990). -/
@[artikel "139" 1]
def art139_betaaldag (dagtekening : Dag) (volgensVerordening : Option Dag) : Dag := volgensVerordening.getD (Invorderingswet1990.art9_lid1_invorderbaar dagtekening)

/-- Art. 139 lid 2: samen betalen met een andere vordering, zoals de drinkwaterrekening, kan alleen als de verordening dat bepaalt. -/
@[artikel "139" 2]
def art139_lid2_samenBetalen (inVerordening tegelijkEnOpDezelfdeWijze : Bool) : Bool := inVerordening && tegelijkEnOpDezelfdeWijze

/-- Art. 140: bij een vordering onder derden gelden de regels van de Minister van Financiën, niet die van het dagelijks bestuur; dat wijkt af van art. 123 lid 4. -/
@[artikel "140"]
def art140_regelsVanMinister (vorderingLid1OfLid4 : Bool) : Bool := vorderingLid1OfLid4

vereist Invorderingswet1990 art "19" voor art140_regelsVanMinister omdat "lid 1, 4 en 11: de vordering en de regels daarover"

/-- Art. 141: verrekenen kan ook voordat de betaaltermijn voorbij is. Uitkomst: (nog te betalen, nog terug te krijgen). -/
@[artikel "141"]
def art141_verrekend (teInnen uitTeBetalen : Nat) (_termijnVerstreken : Bool) : Nat × Nat := (teInnen - uitTeBetalen, uitTeBetalen - teInnen)

vereist Invorderingswet1990 art "24" voor art141_verrekend omdat "de verrekening zelf"

/-- Betalen, verrekenen en vorderen gaan als bij gemeentelijke belastingen. -/
theorem betalen_alsGemeentewet (d : Dag) (v : Option Dag) (a b t : Nat) (x y : Bool) : art139_betaaldag d v = Gemeentewet.art250_betaaldag d v ∧ art139_lid2_samenBetalen x y = Gemeentewet.art250_lid2_samenBetalen x y ∧ art141_verrekend a b x = Gemeentewet.art252_verrekend a b x ∧
    art140_regelsVanMinister x = (Gemeentewet.art251_regelsVan x == "Minister van Financiën") ∧ art139_betaaldag d (some t) = t ∧ art141_verrekend 100 30 false = (70, 0) := by
  refine ⟨by cases v <;> rfl, rfl, rfl, by cases x <;> decide, rfl, rfl⟩

/-- Art. 142 lid 1 en 2: de aanslag staat op naam van een van de belastingplichtigen; bij een onroerende zaak is zij op de hele zaak verhaalbaar. -/
@[artikel "142" 1, artikel "142" 2]
def art142_verhaalbaar (uitGenotOnroerendeZaak : Bool) (waardeZaak aandeel : Nat) : Nat := if uitGenotOnroerendeZaak then waardeZaak else aandeel

/-- Art. 142 lid 3 en 5: wat de betaler op ieder van de anderen kan verhalen, naar evenredigheid, tenzij zij iets anders overeenkwamen. -/
@[artikel "142" 3, artikel "142" 5]
def art142_verhaal (aanslag eigenPlicht : Nat) (anderen : List Nat) (overeenkomst : Option (List Nat)) : List Nat := overeenkomst.getD (anderen.map fun plicht => aanslag * plicht / (eigenPlicht + anderen.sum))

/-- Art. 142 lid 4: wie bij de rechtbank in beroep kan: ook een belastingplichtige die niet op het biljet staat. -/
@[artikel "142" 4]
def art142_lid4_beroep (opBiljet belastingplichtige toepassingLid1 : Bool) : Bool := opBiljet || (belastingplichtige && toepassingLid1)

vereist AlgemeneWetInzakeRijksbelastingen art "26a" lid 3 voor art142_lid4_beroep omdat "van overeenkomstige toepassing"

/-- **Van drie broers met samen een weiland kan er één de hele aanslag krijgen**; hij kan twee derde op de anderen verhalen, en ook zij kunnen in beroep. -/
theorem art142_weiland (o b t : Bool) (w a : Nat) : art142_verhaal 900 1 [1, 1] none = [300, 300] ∧ art142_verhaal 900 1 [1, 1] (some [0, 900]) = [0, 900] ∧ art142_verhaalbaar true w a = w ∧ art142_verhaalbaar false w a = a ∧ art142_lid4_beroep o b t = (o || (b && t)) := ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- Art. 143: artikelen van de Algemene wet inzake rijksbelastingen die ook via art. 66 Invorderingswet 1990 niet gelden, met de leden (leeg: het hele artikel). -/
@[artikel "143"]
def art143_buitenToepassing : List (String × List Nat) := [("76", []), ("80", [2, 3, 4]), ("82", []), ("84", []), ("86", []), ("87", [])]

vereist Invorderingswet1990 art "66" voor art143_buitenToepassing omdat "die bepaling verklaart de artikelen van toepassing"

/-- Wat bij de heffing niet geldt (art. 126), geldt ook hier niet. -/
theorem art143_volgt126 : art143_buitenToepassing.all (fun a => art126_buitenToepassing.contains a.1 || art126_ledenBuitenToepassing.contains a) = true ∧ (art143_buitenToepassing.filter (·.2.isEmpty)).map (·.1) = Gemeentewet.art254_buitenToepassing ∧ ("80", [2, 3, 4]) ∈ art143_buitenToepassing := by decide

/-- Art. 144 lid 1: wie kwijtschelding verleent, van art. 26 en 26a Invorderingswet 1990: de invorderingsambtenaar. -/
@[artikel "144" 1]
def art144_lid1_verlener : Gemeentewet.Belastingambtenaar := .invordering

/-- Art. 144 lid 2–4: de kwijtschelding bij het beleid van het algemeen bestuur. `rijk`: het bedrag volgens de rijksregels. Minder of niets kan altijd; ruimer alleen binnen de regels van de ministers, en dan nooit minder dan het Rijk. -/
@[artikel "144" 2, artikel "144" 3, artikel "144" 4]
def kwijtschelding (schuld rijk : Nat) : Gemeentewet.Kwijtscheldingsbeleid → Nat
  | .rijksregels => min schuld rijk
  | .geen => 0
  | .gedeeltelijk procent => min schuld rijk * min procent 100 / 100
  | .ruimer volgensNormen binnenRegels => if binnenRegels then min schuld (max volgensNormen rijk) else min schuld rijk

vereist Invorderingswet1990 art "26" voor kwijtschelding omdat "de kwijtscheldingsregels van de Minister van Financiën"
vereist Invorderingswet1990 art "26a" voor kwijtschelding omdat "kwijtschelding voor gedupeerden van de toeslagenaffaire"

/-- Art. 144 lid 5: hoeft de ambtenaar niet verder in te vorderen? Als het dagelijks bestuur de belasting oninbaar verklaarde. -/
@[artikel "144" 5]
def art144_lid5_moetInvorderen (oninbaarVerklaardDoor : Option Orgaan) : Bool := oninbaarVerklaardDoor != some .dagelijksBestuur

/-- **Een waterschap mag besluiten dat armoede geen reden voor kwijtschelding is.** Ruimer dan het Rijk kan ook, en is dan nooit slechter. Het beleid is dat van een gemeente. -/
theorem kwijtschelding_beleid (s r n : Nat) (o : Option Orgaan) (b : Gemeentewet.Kwijtscheldingsbeleid) : kwijtschelding s r .geen = 0 ∧ kwijtschelding s r .rijksregels ≤ kwijtschelding s r (.ruimer n true) ∧ kwijtschelding 300 200 (.gedeeltelijk 50) = 100 ∧ kwijtschelding 300 200 (.ruimer 250 true) = 250 ∧
    kwijtschelding 300 200 (.ruimer 250 false) = 200 ∧ (art144_lid5_moetInvorderen o = false ↔ o = some .dagelijksBestuur) ∧ kwijtschelding s r b = b.bedrag s r ∧ art144_lid1_verlener = Gemeentewet.art255_lid1_verlener := by
  refine ⟨rfl, ?_, by decide, by decide, by decide, by rcases o with _ | (_ | _ | _) <;> decide, ?_, rfl⟩
  · simp only [kwijtschelding, ite_true]; omega
  · cases b with
    | ruimer v w => cases w <;> simp [kwijtschelding, Gemeentewet.Kwijtscheldingsbeleid.bedrag]
    | _ => simp [kwijtschelding, Gemeentewet.Kwijtscheldingsbeleid.bedrag]

/-- Art. 145: welke deurwaarders bevoegd zijn: altijd die van het heffende waterschap, en in een ander waterschap ook die van daar, "en desgevraagd verplicht". Voor Caribisch Nederland is er, anders dan bij gemeente en provincie, niets geregeld. -/
@[artikel "145"]
def deurwaarders (inAnderWaterschap : Bool) : List String := ["heffend waterschap"] ++ if inAnderWaterschap then ["waterschap van de plaats"] else []

theorem deurwaarders_eigenBlijft (a : Bool) : "heffend waterschap" ∈ deurwaarders a ∧ ((deurwaarders a).length = 1 ↔ a = false) ∧ (deurwaarders true).length = (Gemeentewet.Executieplaats.andereGemeente).deurwaarders.length := by cases a <;> decide

/-- Waar stukken voor een eigenaar zonder bekend adres in Nederland heen gaan (art. 146). -/
@[artikel "146"]
inductive Bezorgplaats where
  | gewoonAdres | opgegevenAdres
  /-- De persoon zelf, of het parket van het openbaar ministerie waar de zaak ligt. -/
  | persoonOfParket
  deriving DecidableEq, Repr

/-- Art. 146: waar een dwangbevel wordt betekend. Wie in Nederland geen adres heeft, moet er een opgeven; doet hij dat niet, dan volstaat het parket. -/
@[artikel "146"]
def art146_betekening (bekendAdresInNederland adresOpgegeven : Bool) : Bezorgplaats := if bekendAdresInNederland then .gewoonAdres else if adresOpgegeven then .opgegevenAdres else .persoonOfParket

/-- Art. 146: voor welke stukken dat adres dient: over waterschapsbelastingen, en over de kosten van bestuursdwang van art. 5:25 Awb. -/
@[artikel "146"]
def art146_kosten (k : Awb.Bestuursdwangkosten) (vermeld redelijkTenLaste : Nat) : Nat := k.verhaalbaar vermeld redelijkTenLaste

/-- **Een eigenaar in het buitenland die geen adres opgeeft, kan een dwangbevel missen**: het ligt dan bij het parket. -/
theorem art146_parket (b a : Bool) (k : Awb.Bestuursdwangkosten) (v r : Nat) : (art146_betekening b a = .persoonOfParket ↔ b = false ∧ a = false) ∧ art146_betekening false true = .opgegevenAdres ∧ art146_betekening true a = .gewoonAdres ∧ art146_kosten k v r = k.verhaalbaar v r := by
  cases b <;> cases a <;> refine ⟨by decide, by decide, by decide, rfl⟩

/-- Art. 147: kan een algemene maatregel van bestuur dit regelen? Ter aanvulling van hoofdstuk XVIII, als het in het kader daarvan past. Krachtens zo'n maatregel kan niet, waar art. 232h Provinciewet dat wel toelaat. -/
@[artikel "147"]
def art147_aanvulling (bijAmvb _krachtensAmvb past : Bool) : Bool := bijAmvb && past

theorem art147_grenzen (b k p : Bool) : art147_aanvulling b k p = (b && p) ∧ art147_aanvulling false true p = false := ⟨rfl, rfl⟩

end Wetgeving.Waterschapswet
