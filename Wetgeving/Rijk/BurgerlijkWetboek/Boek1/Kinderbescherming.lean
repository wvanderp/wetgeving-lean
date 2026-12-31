import Basis.Terugrekenen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.OuderlijkGezag

/-!
# Burgerlijk Wetboek Boek 1, titel 14: ondertoezichtstelling en beëindiging van gezag (art. 1:254–1:278)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De gronden voor beëindiging van gezag (art. 1:266) staan in `CurateleEnGezag.lean`. `Kinderrechtbesluit.magVerzoeken` zet voor alle beslissingen naast
elkaar wie ze mag vragen. Dat een kind "ernstig in zijn ontwikkeling wordt bedreigd" en wat een "aanvaardbare termijn" is, beoordeelt de rechter.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Gronden (art. 1:254–1:257 en 1:266–1:269) -/

/-- De feiten voor een ondertoezichtstelling. Art. 1:254: "gecertificeerde instelling" is die van art. 1.1 Jeugdwet. -/
@[artikel "1:254", artikel "1:255" 1]
structure Toezichtsfeiten where
  ernstigBedreigd : Bool
  /-- Onder a: de zorg die nodig is voor de minderjarige of voor de ouders met gezag, wordt "door dezen niet of onvoldoende" geaccepteerd. Of ook een weigering van het kind zelf telt, laat de tekst open; dat is hier invoer. -/
  zorgNietGeaccepteerd : Bool
  /-- Onder b: naar verwachting kunnen de ouders binnen een aanvaardbare termijn zelf de verantwoordelijkheid dragen. -/
  oudersBinnenTermijnInStaat : Bool
  deriving DecidableEq, Repr

/-- Art. 1:255 lid 1: de grond voor ondertoezichtstelling (ook voor verlenging, art. 1:260, en opheffing, art. 1:261). -/
@[artikel "1:255" 1, artikel "1:260" 1, artikel "1:261" 1]
def Toezichtsfeiten.grond (f : Toezichtsfeiten) : Bool := f.ernstigBedreigd && f.zorgNietGeaccepteerd && f.oudersBinnenTermijnInStaat

/-- Dezelfde feiten als grond voor beëindiging van het gezag. -/
def Toezichtsfeiten.voorBeeindiging (f : Toezichtsfeiten) (gezagMisbruikt : Bool) : Beeindigingsfeiten :=
  { ernstigBedreigd := f.ernstigBedreigd, nietInStaatBinnenTermijn := !f.oudersBinnenTermijnInStaat, gezagMisbruikt := gezagMisbruikt }

/-- **Ondertoezichtstelling en beëindiging van het gezag sluiten elkaar uit**, misbruik daargelaten: het verschil zit in de verwachting of de ouders het binnen een aanvaardbare termijn weer zelf kunnen. -/
theorem art1_255_266_uitsluitend (f : Toezichtsfeiten) : (f.grond && art1_266_327_kanBeeindigen .ouderlijkGezag (f.voorBeeindiging false)) = false := by
  obtain ⟨a, b, c⟩ := f; cases a <;> cases b <;> cases c <;> rfl

/-- **Wordt alle nodige zorg geaccepteerd, dan is er geen grond voor ondertoezichtstelling, hoe ernstig de bedreiging ook is.** Is er geen uitzicht dat de ouders het zelf weer kunnen, dan kan het gezag wel worden beëindigd, ook van ouders
die meewerken. -/
theorem art1_255_meewerken (uitzicht : Bool) :
    (⟨true, false, uitzicht⟩ : Toezichtsfeiten).grond = false ∧
      art1_266_327_kanBeeindigen .ouderlijkGezag ((⟨true, false, uitzicht⟩ : Toezichtsfeiten).voorBeeindiging false) = !uitzicht := by cases uitzicht <;> decide

/-- Art. 1:261 lid 1: opheffen kan als de grond van art. 1:255 lid 1 "niet langer is vervuld". -/
@[artikel "1:261" 1]
def art1_261_magOpheffen (f : Toezichtsfeiten) : Bool := !f.grond

/-- Een jaar erbij: art. 1:260 lid 1, 1:265c lid 2 en 1:265e lid 3 laten "telkens" verlengen "met ten hoogste een jaar". Het nieuwe einde ligt na het oude, en wat al is afgelopen (`gegeven` na `tot`) wordt niet meer
verlengd. -/
@[artikel "1:260" 1, artikel "1:265c" 2, artikel "1:265e" 3]
def jaarverlenging (gegeven tot nieuwTot : Dag) : Bool := decide (gegeven ≤ tot) && decide (tot < nieuwTot) && decide (nieuwTot ≤ Kalender.jarenLater tot 1)

/-- Art. 1:255 lid 4: de beschikking noemt de concrete bedreigingen en een daarop afgestemde duur. Art. 1:262 lid 1 verwijst daarnaar als "artikel 255, vijfde lid"; lid 5 gaat over andere kinderen, bedoeld is lid 4. -/
@[artikel "1:255" 4, artikel "1:262" 1]
structure Toezichtsbeschikking where
  bedreigingen : List String
  ingang : Dag
  /-- De door de rechter bepaalde duur, als laatste dag. -/
  tot : Dag
  deriving DecidableEq, Repr

/-- Art. 1:258: hoogstens een jaar, los van de voorlopige ondertoezichtstelling. Gekozen lezing: een jaar loopt tot en met dezelfde datum een jaar later. -/
@[artikel "1:255" 4, artikel "1:258"]
def Toezichtsbeschikking.geldig (b : Toezichtsbeschikking) : Bool :=
  !b.bedreigingen.isEmpty && decide (b.ingang ≤ b.tot) && decide (b.tot ≤ Kalender.jarenLater b.ingang 1)

/-- Art. 1:255 lid 5: een kind dat niet in het verzoek staat. -/
@[artikel "1:255" 5]
structure Toezichtsaanvulling where
  /-- Er is een verzoek als bedoeld in lid 2. -/
  verzoekLid2 : Bool := true
  /-- Dat verzoek betreft ook dit kind al. -/
  kindInVerzoek : Bool := false
  /-- De ouders of de ouder op wie het verzoek ziet, oefenen ook over dit kind het gezag uit. -/
  onderGezagZelfdeOuders : Bool := true
  /-- "Op verzoek van de raad voor de kinderbescherming of ambtshalve". -/
  verzoekRaadOfAmbtshalve : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:255 lid 5: betreft een verzoek niet alle kinderen over wie de ouders gezag hebben, dan kan de kinderrechter het aanvullen en de anderen ook onder toezicht stellen, "mits aan de grond van het eerste lid is voldaan". -/
@[artikel "1:255" 5]
def art1_255_lid5_aanvullen (f : Toezichtsfeiten) (a : Toezichtsaanvulling) : Bool :=
  a.verzoekLid2 && !a.kindInVerzoek && a.onderGezagZelfdeOuders && a.verzoekRaadOfAmbtshalve && f.grond

/-- **De kinderrechter kan broers en zussen meenemen, maar niet uit het niets beginnen**: er moet een verzoek liggen, en een stiefkind over wie deze ouders geen gezag hebben valt erbuiten. -/
theorem art1_255_lid5_verzoek (f : Toezichtsfeiten) (a : Toezichtsaanvulling) : art1_255_lid5_aanvullen f { a with verzoekLid2 := false } = false ∧
    art1_255_lid5_aanvullen f { a with onderGezagZelfdeOuders := false } = false ∧ art1_255_lid5_aanvullen f {} = f.grond := by
  simp [art1_255_lid5_aanvullen]

/-- De grond voor een maatregel met spoed: voorlopige ondertoezichtstelling (art. 1:257 lid 1) en schorsing van het gezag (art. 1:268 lid 1 onder a). -/
@[artikel "1:257" 1, artikel "1:268" 1]
structure Spoedgrond where
  /-- "Een ernstig vermoeden" dat de gewone grond is vervuld: die van art. 1:255 lid 1, of bij schorsing die van art. 1:266 lid 1. -/
  ernstigVermoeden : Bool
  /-- Er is "een acute en ernstige bedreiging voor de minderjarige". -/
  acuutEnErnstig : Bool
  /-- De maatregel is "noodzakelijk" om die bedreiging weg te nemen. -/
  maatregelNoodzakelijk : Bool
  deriving DecidableEq, Repr

@[artikel "1:257" 1, artikel "1:268" 1]
def Spoedgrond.aanwezig (s : Spoedgrond) : Bool := s.ernstigVermoeden && s.acuutEnErnstig && s.maatregelNoodzakelijk

/-- Art. 1:257: voorlopig, op de grond van lid 1 en voor hoogstens drie maanden (lid 2). -/
@[artikel "1:257" 1, artikel "1:257" 2]
def art1_257_voorlopig (s : Spoedgrond) (ingang tot : Dag) : Bool := s.aanwezig && decide (ingang ≤ tot) && decide (tot ≤ Kalender.maandenLater ingang 3)

/-- **Is het kind al veilig, dan is er geen voorlopige ondertoezichtstelling**, ook al is de bedreiging acuut en ernstig: de maatregel moet nodig zijn om haar weg te nemen. -/
theorem art1_257_nietNodig (v a : Bool) (i t : Dag) : art1_257_voorlopig ⟨v, a, false⟩ i t = false := by simp [art1_257_voorlopig, Spoedgrond.aanwezig]

/-- Een uitgesproken voorlopige ondertoezichtstelling. -/
@[artikel "1:257" 2]
structure VoorlopigToezicht where
  ingang : Dag
  tot : Dag
  /-- De eerste dag dat zij door herroeping niet meer geldt; herroepen kan "te allen tijde". -/
  herroepenOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:257 lid 2: loopt het voorlopige toezicht op deze dag? -/
@[artikel "1:257" 2]
def VoorlopigToezicht.geldtOp (t : VoorlopigToezicht) (op : Dag) : Bool :=
  decide (t.ingang ≤ op) && decide (op ≤ min t.tot (Kalender.maandenLater t.ingang 3)) && t.herroepenOp.all fun h => decide (op < h)

/-- **De kinderrechter kan het voorlopige toezicht elke dag beëindigen**, ook de dag na de beslissing; langer dan drie maanden loopt het nooit. -/
theorem art1_257_lid2_herroepen (t : VoorlopigToezicht) (h op : Dag) : (h ≤ op → ({ t with herroepenOp := some h } : VoorlopigToezicht).geldtOp op = false) ∧
    (Kalender.maandenLater t.ingang 3 < op → t.geldtOp op = false) := by
  constructor
  · intro hh; simp [VoorlopigToezicht.geldtOp, Nat.not_lt.mpr hh]
  · intro hh
    have : ¬ op ≤ min t.tot (Kalender.maandenLater t.ingang 3) := fun hc => Nat.not_lt.mpr (Nat.le_trans hc (Nat.min_le_right _ _)) hh
    simp [VoorlopigToezicht.geldtOp, this]

/-- **Zonder verlenging kan het toezicht samen vijftien maanden duren**, want de voorlopige drie maanden tellen niet mee voor het jaar (art. 1:258). -/
theorem art1_258_vijftienMaanden :
    let v := Datum.nr ⟨2024, 2, 9⟩; let o := Datum.nr ⟨2024, 5, 9⟩; let e := Datum.nr ⟨2025, 5, 9⟩
    art1_257_voorlopig ⟨true, true, true⟩ v o = true ∧ (⟨["verwaarlozing"], o, e⟩ : Toezichtsbeschikking).geldig = true ∧ Kalender.maandenLater v 15 = e := by decide +kernel

/-- **De grens ligt op dezelfde datum: een jaar voor het toezicht, drie maanden voor het voorlopige toezicht; een dag langer kan niet.** -/
theorem art1_257_258_grens : let i := Datum.nr ⟨2024, 2, 9⟩
    (⟨["verwaarlozing"], i, Datum.nr ⟨2025, 2, 9⟩⟩ : Toezichtsbeschikking).geldig = true ∧ (⟨["verwaarlozing"], i, Datum.nr ⟨2025, 2, 10⟩⟩ : Toezichtsbeschikking).geldig = false ∧
      art1_257_voorlopig ⟨true, true, true⟩ i (Datum.nr ⟨2024, 5, 9⟩) = true ∧ art1_257_voorlopig ⟨true, true, true⟩ i (Datum.nr ⟨2024, 5, 10⟩) = false ∧
      (⟨i, Datum.nr ⟨2024, 5, 9⟩, none⟩ : VoorlopigToezicht).geldtOp i = true ∧ (⟨i, Datum.nr ⟨2024, 5, 9⟩, none⟩ : VoorlopigToezicht).geldtOp (i - 1) = false := by decide +kernel

/-- Art. 1:260 lid 1: telkens hoogstens een jaar erbij, zolang de grond er is; een maximum aantal verlengingen is er niet. -/
@[artikel "1:260" 1]
def art1_260_verlengd (f : Toezichtsfeiten) (gegeven tot nieuwTot : Dag) : Bool := f.grond && jaarverlenging gegeven tot nieuwTot

/-- **Een maatregel eindigt niet voor hij begint, een verlenging maakt hem niet korter, en een afgelopen toezicht wordt niet meer verlengd.** Precies een jaar erbij kan. -/
theorem art1_258_260_duur (f : Toezichtsfeiten) (b : List String) (s : Spoedgrond) (i t g : Dag) :
    (t < i → (⟨b, i, t⟩ : Toezichtsbeschikking).geldig = false ∧ art1_257_voorlopig s i t = false) ∧ (t ≤ i → art1_260_verlengd f g i t = false) ∧ (i < g → art1_260_verlengd f g i t = false) ∧
    art1_260_verlengd ⟨true, true, true⟩ (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2025, 2, 9⟩) = true := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, by decide +kernel⟩
  · simp [Toezichtsbeschikking.geldig, art1_257_voorlopig, Nat.not_le.mpr h]
  · simp [art1_260_verlengd, jaarverlenging, Nat.not_lt.mpr h]
  · simp [art1_260_verlengd, jaarverlenging, Nat.not_le.mpr h]

/-- **Kunnen de ouders het binnen een aanvaardbare termijn niet meer, dan kan het toezicht worden opgeheven maar niet verlengd.** De weg is dan beëindiging van het gezag. Zolang verlengen kan, kan opheffen niet. -/
theorem art1_261_spiegel (f : Toezichtsfeiten) (g t n : Dag) : (art1_260_verlengd f g t n = true → art1_261_magOpheffen f = false) ∧
    art1_261_magOpheffen { f with oudersBinnenTermijnInStaat := false } = true ∧ art1_261_magOpheffen ⟨true, true, true⟩ = false := by
  refine ⟨fun h => ?_, by simp [art1_261_magOpheffen, Toezichtsfeiten.grond], rfl⟩
  simp only [art1_260_verlengd, Bool.and_eq_true] at h
  simp [art1_261_magOpheffen, h.1]

/-! ## De raad brengt de zaak niet zelf voor de rechter (art. 1:255 lid 3 en 1:267 lid 2) -/

/-- Art. 1:255 lid 3 en 1:267 lid 2: de raad vraagt het oordeel van de rechter "binnen twee weken na de dagtekening van dat verzoek". -/
@[artikel "1:255" 3, artikel "1:267" 2]
def raadVraagtOordeelVoor (dagtekeningVerzoek : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekeningVerzoek (.weken 2)

/-- De maatregel waarover het oordeel wordt gevraagd. -/
@[artikel "1:255" 3, artikel "1:267" 2]
inductive Oordeelsroute where
  | ondertoezichtstelling
  | beeindigingGezag
  /-- Art. 1:268 lid 4: art. 1:267 geldt overeenkomstig voor schorsing. -/
  | schorsing
  deriving DecidableEq, Repr

/-- Wie om het onderzoek of het oordeel vraagt. -/
@[artikel "1:255" 3, artikel "1:267" 2]
inductive Oordeelsvrager where
  | college
  | burgemeester
  /-- De instelling die de ondertoezichtstelling uitvoert. -/
  | gecertificeerdeInstelling
  deriving DecidableEq, Repr

/-- Van wie het verzoek tot onderzoek komt: het college (art. 2.4 lid 1 Jeugdwet), of bij beëindiging van het gezag de instelling. -/
@[artikel "1:255" 3, artikel "1:267" 2]
def Oordeelsroute.onderzoekDoor : Oordeelsroute → Oordeelsvrager
  | .ondertoezichtstelling => .college
  | .beeindigingGezag | .schorsing => .gecertificeerdeInstelling

/-- Wie de raad daarna kan verzoeken het oordeel van de rechter te vragen: niet het college maar de burgemeester, of dezelfde instelling. -/
@[artikel "1:255" 3, artikel "1:267" 2]
def Oordeelsroute.oordeelDoor : Oordeelsroute → Oordeelsvrager
  | .ondertoezichtstelling => .burgemeester
  | .beeindigingGezag | .schorsing => .gecertificeerdeInstelling

/-- Een geval waarin de raad na een verzoek tot onderzoek niet zelf naar de rechter gaat. -/
@[artikel "1:255" 3, artikel "1:267" 2]
structure Oordeelsvraag where
  route : Oordeelsroute
  onderzoekVan : Oordeelsvrager
  /-- De raad doet zelf het verzoek om de maatregel. -/
  raadVerzoekt : Bool := false
  /-- De dag waarop de schriftelijke mededeling van de raad is ontvangen. -/
  mededeling : Option Dag := none
  /-- Wie de raad verzoekt het oordeel van de rechter te vragen, met de dagtekening. -/
  oordeelsverzoek : Option (Oordeelsvrager × Dag) := none
  deriving DecidableEq, Repr

/-- Eerste zin: gaat de raad niet tot een verzoek over, dan deelt hij dat schriftelijk mee aan wie om het onderzoek vroeg. -/
@[artikel "1:255" 3, artikel "1:267" 2]
def Oordeelsvraag.moetMededelen (q : Oordeelsvraag) : Bool := q.onderzoekVan == q.route.onderzoekDoor && !q.raadVerzoekt

/-- Tweede en derde zin: de laatste dag waarop de raad het oordeel van de rechter vraagt; `none`: daartoe is hij niet verplicht. Het verzoek aan de raad kan pas "na ontvangst van die mededeling". -/
@[artikel "1:255" 3, artikel "1:267" 2]
def Oordeelsvraag.raadVraagtVoor (q : Oordeelsvraag) : Option Dag := match q.mededeling, q.oordeelsverzoek with
  | some m, some (wie, d) => if q.moetMededelen && wie == q.route.oordeelDoor && decide (m ≤ d) then raadVraagtOordeelVoor d else none
  | _, _ => none

/-- Laatste zin: "in dat geval", als de raad het oordeel heeft gevraagd (`raadVroeg`), kan de rechter de maatregel ambtshalve uitspreken. De gewone grond blijft nodig; voor schorsing is dat een andere, zie `Oordeelsvraag.ambtshalveSchorsen`. -/
@[artikel "1:255" 3, artikel "1:267" 2]
def Oordeelsvraag.ambtshalve (q : Oordeelsvraag) (raadVroeg : Bool) (f : Toezichtsfeiten) (gezagMisbruikt : Bool := false) : Bool :=
  q.raadVraagtVoor.isSome && raadVroeg && match q.route with
    | .ondertoezichtstelling => f.grond
    | .beeindigingGezag => art1_266_327_kanBeeindigen .ouderlijkGezag (f.voorBeeindiging gezagMisbruikt)
    | .schorsing => false

/-- **De burgemeester kan de raad pas naar de rechter sturen als het college bericht heeft gekregen**, en het college kan dat zelf niet. Op een verzoek van vrijdag 26 januari 2024 vraagt de raad uiterlijk op 9 februari het oordeel. Daarna kan de
kinderrechter zelf beslissen, maar niet zonder dat de raad het heeft gevraagd. -/
theorem art1_255_lid3_burgemeester :
    let q (m d : Datum) (wie : Oordeelsvrager) : Oordeelsvraag := { route := .ondertoezichtstelling, onderzoekVan := .college, mededeling := some m.nr, oordeelsverzoek := some (wie, d.nr) }
    (q ⟨2024, 1, 24⟩ ⟨2024, 1, 26⟩ .burgemeester).raadVraagtVoor = some (Datum.nr ⟨2024, 2, 9⟩) ∧ (q ⟨2024, 1, 26⟩ ⟨2024, 1, 26⟩ .burgemeester).raadVraagtVoor = some (Datum.nr ⟨2024, 2, 9⟩) ∧
      (q ⟨2024, 1, 29⟩ ⟨2024, 1, 26⟩ .burgemeester).raadVraagtVoor = none ∧
      (q ⟨2024, 1, 24⟩ ⟨2024, 1, 26⟩ .college).raadVraagtVoor = none ∧ (q ⟨2024, 1, 24⟩ ⟨2024, 1, 26⟩ .burgemeester).ambtshalve true ⟨true, true, true⟩ = true ∧
      (q ⟨2024, 1, 24⟩ ⟨2024, 1, 26⟩ .burgemeester).ambtshalve false ⟨true, true, true⟩ = false := by decide +kernel

/-- **Bij beëindiging van het gezag is het de instelling die de raad kan dwingen, niet de burgemeester.** -/
theorem art1_267_lid2_instelling :
    let q (wie : Oordeelsvrager) : Oordeelsvraag := { route := .beeindigingGezag, onderzoekVan := .gecertificeerdeInstelling, mededeling := some (Datum.nr ⟨2024, 1, 24⟩), oordeelsverzoek := some (wie, Datum.nr ⟨2024, 1, 26⟩) }
    (q .gecertificeerdeInstelling).raadVraagtVoor = some (Datum.nr ⟨2024, 2, 9⟩) ∧ (q .burgemeester).raadVraagtVoor = none ∧ (q .gecertificeerdeInstelling).ambtshalve true ⟨true, false, false⟩ = true ∧
      ({ q .gecertificeerdeInstelling with raadVerzoekt := true } : Oordeelsvraag).moetMededelen = false := by decide +kernel

/-! ## Asielzoekende kinderen (art. 1:256) -/

/-- Art. 1:256 lid 1 en 2: een asielzoekend kind in een opvangcentrum kan onder toezicht komen van een aanvaarde rechtspersoon; wanneer, staat in `AanvaardeRechtspersoon.toezichtOp` (`Samenhang/Asielkind.lean`). Lid 3: afdeling 4 en 5 gelden dan
overeenkomstig, dus waar hieronder "gecertificeerde instelling" staat, is ook hij bedoeld. -/
@[artikel "1:256" 1, artikel "1:256" 2, artikel "1:256" 3]
structure AanvaardeRechtspersoon where
  aanvaardDoorMinister : Bool
  /-- Lid 2: aanvaard tot deze dag. -/
  tot : Option Dag := none
  voldoetAanVoorwaarden : Bool := true
  deriving DecidableEq, Repr

@[artikel "1:256" 1, artikel "1:256" 2, artikel "1:302" 2, artikel "1:302" 3]
def AanvaardeRechtspersoon.bevoegd (r : AanvaardeRechtspersoon) (op : Dag) : Bool := r.aanvaardDoorMinister && r.voldoetAanVoorwaarden && r.tot.all (fun t => decide (op ≤ t))

/-- Lid 4, tweede zin: voldoet de rechtspersoon niet meer aan de eisen, dan vervangt de kinderrechter hem ambtshalve, tenzij voortzetting "om reden van continuïteit noodzakelijk is". -/
@[artikel "1:256" 4]
def art1_256_ambtshalveVervangen (r : AanvaardeRechtspersoon) (op : Dag) (continuiteitNodig : Bool) : Bool := !r.bevoegd op && !continuiteitNodig

/-- Een mogelijke opvolger van de rechtspersoon. -/
@[artikel "1:256" 4]
structure Vervanger where
  gecertificeerd : Bool := true
  /-- De gemeenten waarmee hij "een contract of een subsidierelatie" heeft. -/
  gemeenten : List String
  deriving DecidableEq, Repr

/-- Lid 4: wie bij vervanging wordt benoemd: een gecertificeerde instelling die een contract of subsidierelatie heeft met de gemeente waar het kind zijn woonplaats als bedoeld in de Jeugdwet heeft. -/
@[artikel "1:256" 4]
def Vervanger.benoembaar (v : Vervanger) (woongemeente : String) : Bool := v.gecertificeerd && v.gemeenten.contains woongemeente

/-- **Loopt de aanvaarding af, dan volgt een instelling die voor de gemeente van het kind werkt**, tenzij de continuïteit iets anders vergt. Een andere aanvaarde rechtspersoon kan het niet worden. -/
theorem art1_256_lid4_opvolger (d op : Dag) (h : d < op) (g : List String) (w : String) :
    art1_256_ambtshalveVervangen { aanvaardDoorMinister := true, tot := some d } op false = true ∧ art1_256_ambtshalveVervangen { aanvaardDoorMinister := true, tot := some d } op true = false ∧
    art1_256_ambtshalveVervangen { aanvaardDoorMinister := true } op false = false ∧ (⟨false, g⟩ : Vervanger).benoembaar w = false ∧
    ({ gemeenten := ["Nissewaard"] } : Vervanger).benoembaar "Nissewaard" = true ∧ ({ gemeenten := ["Nissewaard"] } : Vervanger).benoembaar "Utrecht" = false := by
  refine ⟨?_, by simp [art1_256_ambtshalveVervangen], by simp [art1_256_ambtshalveVervangen, AanvaardeRechtspersoon.bevoegd], rfl, by decide, by decide⟩
  simp [art1_256_ambtshalveVervangen, AanvaardeRechtspersoon.bevoegd, Nat.not_le.mpr h]

vereist Vreemdelingenwet2000 art "28" voor AanvaardeRechtspersoon omdat "art. 1:256 lid 1: de aanvraag van een asielvergunning"
vereist WetCentraalOrgaanOpvangAsielzoekers art "1" voor AanvaardeRechtspersoon omdat "art. 1:256 lid 1: het opvangcentrum"
vereist Jeugdwet art "1.1" voor Vervanger.benoembaar omdat "art. 1:254 en 1:256 lid 4: wat een gecertificeerde instelling is, en de woonplaats van het kind"
vereist Jeugdwet art "2.4" lid 1 voor Oordeelsvraag.moetMededelen omdat "art. 1:255 lid 3: het verzoek tot onderzoek van het college"

/-! ## Wie mag wat vragen -/

/-- Betrokkenen bij een kinderbeschermingsmaatregel. -/
inductive Jeugdpartij where
  /-- De instelling die het toezicht heeft; bij een kind van art. 1:256 de aanvaarde rechtspersoon (lid 3 van dat artikel). -/
  | gecertificeerdeInstelling
  | raad
  | openbaarMinisterie
  | ouderMetGezag
  /-- `verzorgtInGezin`: hij verzorgt en voedt het kind op als behorende tot zijn gezin. -/
  | ouderZonderGezag (verzorgtInGezin : Bool := false)
  /-- Wie, zonder ouder te zijn, het kind als lid van zijn gezin verzorgt en opvoedt; `jaar`: al ten minste een jaar. -/
  | verzorger (jaar : Bool)
  /-- De minderjarige van twaalf jaar of ouder. -/
  | minderjarige
  | omgangsgerechtigde
  /-- De zorgaanbieder of aanbieder van jeugdhulp; `kindDaarGeplaatst`: "waar de minderjarige is geplaatst" (art. 1:262b). -/
  | zorgOfJeugdhulpaanbieder (kindDaarGeplaatst : Bool)
  deriving DecidableEq, Repr

/-- Beslissingen van de kinderrechter en de rechtbank in afdeling 4 en 5. -/
@[artikel "1:255" 2, artikel "1:257" 2, artikel "1:259", artikel "1:260" 2, artikel "1:261" 2, artikel "1:262b", artikel "1:263" 3, artikel "1:264" 1, artikel "1:265b", artikel "1:265c" 2,
  artikel "1:265d" 4, artikel "1:265e" 5, artikel "1:265g", artikel "1:265h", artikel "1:265i", artikel "1:267" 1, artikel "1:268" 4, artikel "1:277" 1, artikel "1:278" 1]
inductive Kinderrechtbesluit where
  /-- Ook voorlopig (art. 1:257). -/
  | ondertoezichtstelling
  | vervangingInstelling
  | verlengingToezicht
  | opheffingToezicht
  | geschilUitvoering
  | bekrachtigingAanwijzing
  | vervallenAanwijzing
  | uithuisplaatsing
  | verlengingUithuisplaatsing
  | intrekkingUithuisplaatsing
  | gedeeltelijkGezag
  | omgangsregeling
  | wijzigingOmgangsregeling
  | medischeBehandeling
  | wijzigingVerblijf
  /-- Ook schorsing (art. 1:268 lid 4). -/
  | beeindigingGezag
  | herstelGezag
  deriving DecidableEq, Repr

/-- Wie een beslissing rechtstreeks kan vragen. Art. 1:262b en 1:265d lid 2 noemen wie het kind "als behorende tot zijn gezin verzorgt en opvoedt" zonder, zoals art. 1:255 lid 2, de ouder uit te sluiten: ook een ouder zonder gezag bij wie het kind woont,
valt eronder. -/
@[artikel "1:255" 2, artikel "1:257" 2, artikel "1:259", artikel "1:260" 2, artikel "1:261" 2, artikel "1:262b", artikel "1:263" 3, artikel "1:264" 1, artikel "1:265b" 1, artikel "1:265b" 2,
  artikel "1:265c" 2, artikel "1:265d" 4, artikel "1:265e" 5, artikel "1:265g" 1, artikel "1:265g" 2, artikel "1:265h" 1, artikel "1:265i" 2, artikel "1:267" 1, artikel "1:268" 4, artikel "1:277" 1, artikel "1:278" 1]
def Kinderrechtbesluit.rechtstreeks : Kinderrechtbesluit → Jeugdpartij → Bool
  | .ondertoezichtstelling, p | .beeindigingGezag, p => p == .raad || p == .openbaarMinisterie
  | .vervangingInstelling, p => p == .gecertificeerdeInstelling || p == .raad || p == .ouderMetGezag || p == .minderjarige
  | .geschilUitvoering, p => match p with
    | .ouderMetGezag | .minderjarige | .gecertificeerdeInstelling | .verzorger _ => true
    | .ouderZonderGezag verzorgt => verzorgt
    | .zorgOfJeugdhulpaanbieder geplaatst => geplaatst
    | _ => false
  | .vervallenAanwijzing, p => p == .ouderMetGezag || p == .minderjarige
  | .uithuisplaatsing, p => p == .gecertificeerdeInstelling || p == .raad || p == .openbaarMinisterie
  | .intrekkingUithuisplaatsing, p => match p with
    | .ouderMetGezag | .minderjarige | .verzorger _ => true
    | .ouderZonderGezag verzorgt => verzorgt
    | _ => false
  | .wijzigingOmgangsregeling, p => p == .ouderMetGezag || p == .omgangsgerechtigde || p == .minderjarige || p == .gecertificeerdeInstelling
  | .herstelGezag, p => (p matches .ouderZonderGezag _) || p == .raad
  | .verlengingToezicht, p | .opheffingToezicht, p | .bekrachtigingAanwijzing, p | .verlengingUithuisplaatsing, p | .gedeeltelijkGezag, p | .omgangsregeling, p | .medischeBehandeling, p
  | .wijzigingVerblijf, p => p == .gecertificeerdeInstelling

/-- Wie een beslissing pas kan vragen als de eerst aangewezene (de raad bij art. 1:255 en 1:267, anders de gecertificeerde instelling) dat niet doet. -/
@[artikel "1:255" 2, artikel "1:260" 2, artikel "1:261" 2, artikel "1:265c" 2, artikel "1:265e" 5, artikel "1:267" 1]
def Kinderrechtbesluit.subsidiair : Kinderrechtbesluit → Jeugdpartij → Bool
  | .ondertoezichtstelling, p => match p with
    | .ouderMetGezag | .ouderZonderGezag _ | .verzorger _ => true
    | _ => false
  | .beeindigingGezag, p => p == .verzorger true
  | .verlengingToezicht, p => match p with
    | .raad | .ouderMetGezag | .ouderZonderGezag _ | .verzorger _ | .openbaarMinisterie => true
    | _ => false
  | .opheffingToezicht, p => p == .raad || p == .ouderMetGezag || p == .minderjarige
  | .verlengingUithuisplaatsing, p => p == .raad || p == .openbaarMinisterie
  | .gedeeltelijkGezag, p => match p with
    | .raad | .verzorger _ => true
    | _ => false
  | _, _ => false

/-- Mag deze partij het verzoek doen? -/
def Kinderrechtbesluit.magVerzoeken (b : Kinderrechtbesluit) (p : Jeugdpartij) (eersteDoetHetNiet : Bool) : Bool := b.rechtstreeks p || (eersteDoetHetNiet && b.subsidiair p)

/-- **Een kind van twaalf kan vragen het toezicht te stoppen, niet om het te beginnen of te verlengen.** Het kan de aanwijzing, de uithuisplaatsing en de instelling aanvechten, maar niet om bescherming vragen. -/
theorem art1_255_kindNietZelf (e : Bool) :
    Kinderrechtbesluit.opheffingToezicht.magVerzoeken .minderjarige true = true ∧ Kinderrechtbesluit.ondertoezichtstelling.magVerzoeken .minderjarige e = false ∧
      Kinderrechtbesluit.verlengingToezicht.magVerzoeken .minderjarige e = false ∧ Kinderrechtbesluit.vervallenAanwijzing.magVerzoeken .minderjarige e = true ∧
      Kinderrechtbesluit.intrekkingUithuisplaatsing.magVerzoeken .minderjarige e = true ∧ Kinderrechtbesluit.vervangingInstelling.magVerzoeken .minderjarige e = true := by cases e <;> decide

/-- **Wie de kinderrechter waarom kan vragen, verschilt per beslissing.** De raad kan een andere instelling of een uithuisplaatsing vragen, maar geen geschil over de uitvoering voorleggen en de machtiging niet laten intrekken; een ouder met gezag kan geen
uithuisplaatsing vragen. Verlenging van de machtiging vragen de raad en het openbaar ministerie alleen als de instelling het niet doet. -/
theorem kinderrechtbesluit_wie :
    let allen : List Jeugdpartij := [.gecertificeerdeInstelling, .raad, .openbaarMinisterie, .ouderMetGezag, .ouderZonderGezag, .verzorger true, .minderjarige, .omgangsgerechtigde]
    allen.filter Kinderrechtbesluit.vervangingInstelling.rechtstreeks = [.gecertificeerdeInstelling, .raad, .ouderMetGezag, .minderjarige] ∧
    allen.filter Kinderrechtbesluit.geschilUitvoering.rechtstreeks = [.gecertificeerdeInstelling, .ouderMetGezag, .verzorger true, .minderjarige] ∧
    allen.filter Kinderrechtbesluit.uithuisplaatsing.rechtstreeks = [.gecertificeerdeInstelling, .raad, .openbaarMinisterie] ∧
    allen.filter Kinderrechtbesluit.intrekkingUithuisplaatsing.rechtstreeks = [.ouderMetGezag, .verzorger true, .minderjarige] ∧
    allen.filter Kinderrechtbesluit.wijzigingOmgangsregeling.rechtstreeks = [.gecertificeerdeInstelling, .ouderMetGezag, .minderjarige, .omgangsgerechtigde] ∧
    allen.filter Kinderrechtbesluit.opheffingToezicht.subsidiair = [.raad, .ouderMetGezag, .minderjarige] ∧
    allen.filter Kinderrechtbesluit.verlengingUithuisplaatsing.subsidiair = [.raad, .openbaarMinisterie] ∧
    allen.filter Kinderrechtbesluit.uithuisplaatsing.subsidiair = [] := by decide

/-- **Het openbaar ministerie en een ouder zonder gezag kunnen het toezicht laten beginnen en verlengen, maar niet laten opheffen.** -/
theorem art1_261_eenrichting (p : Jeugdpartij) (h : p = .openbaarMinisterie ∨ p = .ouderZonderGezag) :
    Kinderrechtbesluit.ondertoezichtstelling.magVerzoeken p true = true ∧ Kinderrechtbesluit.verlengingToezicht.magVerzoeken p true = true ∧
      Kinderrechtbesluit.opheffingToezicht.magVerzoeken p true = false := by rcases h with rfl | rfl <;> decide

/-- **De instelling die het toezicht uitvoert, kan zelf geen beëindiging van het gezag vragen**; zij kan de raad alleen dwingen het de rechtbank voor te leggen (art. 1:267 lid 2). -/
theorem art1_267_instelling (e : Bool) : Kinderrechtbesluit.beeindigingGezag.magVerzoeken .gecertificeerdeInstelling e = false := by cases e <;> decide

/-! ## Uitvoering van het toezicht (art. 1:262–1:265) -/

/-- Art. 1:262: waar de inspanningen van de instelling op gericht zijn. Art. 1:262a is ingetrokken voordat het in werking trad. -/
@[artikel "1:262" 1, artikel "1:262" 2, artikel "1:262" 3]
inductive Toezichtstaak where
  /-- Lid 1: toezicht houden en zorgen voor hulp en steun, zodat de concrete bedreigingen (art. 1:255 lid 4) binnen de duur van het toezicht worden weggenomen. -/
  | hulpBijConcreteBedreigingen
  /-- Lid 1: de ouders "zoveel mogelijk" zelf de verantwoordelijkheid laten dragen. -/
  | oudersZelfLatenDragen
  /-- Lid 2: de zelfstandigheid van de minderjarige vergroten. -/
  | zelfstandigheidVergroten
  /-- Lid 3: de gezinsband tussen de ouders met gezag en de minderjarige bevorderen. -/
  | gezinsbandBevorderen
  deriving DecidableEq, Repr

/-- Art. 1:262: heeft de instelling deze taak? Die van lid 2 alleen als het ontwikkelingsniveau van de minderjarige "en diens bekwaamheid en behoefte zelfstandig te handelen" daartoe aanleiding geven. -/
@[artikel "1:262" 1, artikel "1:262" 2, artikel "1:262" 3]
def Toezichtstaak.geldt (t : Toezichtstaak) (ontwikkelingGeeftAanleiding bekwaamheidEnBehoefteGevenAanleiding : Bool) : Bool := match t with
  | .zelfstandigheidVergroten => ontwikkelingGeeftAanleiding && bekwaamheidEnBehoefteGevenAanleiding
  | _ => true

/-- **De instelling werkt altijd aan de band met de ouders, en alleen bij een kind dat eraan toe is ook aan zijn zelfstandigheid.** Dat komt erbij ("mede gericht") en vervangt niets. -/
theorem art1_262_mede (t : Toezichtstaak) (o b : Bool) : t.geldt true true = true ∧ (t ≠ .zelfstandigheidVergroten → t.geldt o b = true) ∧
    Toezichtstaak.zelfstandigheidVergroten.geldt o false = false ∧ Toezichtstaak.zelfstandigheidVergroten.geldt false b = false := by
  cases t <;> cases o <;> cases b <;> simp [Toezichtstaak.geldt]

/-- Art. 1:262b: geschillen over de uitvoering, behalve over gedragingen waarvoor de klachtregeling van de Jeugdwet geldt. -/
@[artikel "1:262b"]
def art1_262b_ontvankelijk (p : Jeugdpartij) (klachtJeugdwet : Bool) : Bool := Kinderrechtbesluit.geschilUitvoering.magVerzoeken p false && !klachtJeugdwet

/-- Art. 1:262b, tweede en derde zin: de kinderrechter neemt de beslissing die hem "in het belang van de minderjarige wenselijk voorkomt", maar beproeft eerst een vergelijk tussen de betrokkenen. -/
@[artikel "1:262b"]
def art1_262b_magBeslissen (p : Jeugdpartij) (klachtJeugdwet vergelijkBeproefd wenselijkVoorKind : Bool) : Bool :=
  art1_262b_ontvankelijk p klachtJeugdwet && vergelijkBeproefd && wenselijkVoorKind

/-- **Alleen de aanbieder waar het kind woont, kan een geschil voorleggen**; een ambulante hulpverlener niet. Zonder poging tot een vergelijk beslist de kinderrechter niet. -/
theorem art1_262b_geplaatst (p : Jeugdpartij) (k w : Bool) : art1_262b_ontvankelijk (.zorgOfJeugdhulpaanbieder true) false = true ∧ art1_262b_ontvankelijk (.zorgOfJeugdhulpaanbieder false) k = false ∧
    art1_262b_magBeslissen p k false w = false ∧ art1_262b_magBeslissen .minderjarige false true true = true := by
  refine ⟨rfl, rfl, by simp [art1_262b_magBeslissen], rfl⟩

/-- Art. 1:263 lid 1: een schriftelijke aanwijzing kan als ouder of kind niet instemt met het plan of niet of onvoldoende meewerkt aan de uitvoering, of als dat nodig is om de concrete bedreigingen weg te nemen. -/
@[artikel "1:263" 1]
def art1_263_magAanwijzen (stemtNietInOfWerktNietMee nodigTegenBedreiging : Bool) : Bool := stemtNietInOfWerktNietMee || nodigTegenBedreiging

/-- Art. 1:263 lid 3: bij de bekrachtiging kan een dwangmiddel worden gevraagd, tenzij het belang van het kind zich verzet. -/
@[artikel "1:263" 3]
def art1_263_dwangmiddel (bekrachtigingVerzocht belangVerzet : Bool) : Bool := bekrachtigingVerzocht && !belangVerzet

/-- **Ook wie meewerkt kan een aanwijzing krijgen, als zij nodig is tegen de bedreiging; een dwangmiddel komt er nooit zonder verzoek om bekrachtiging.** -/
theorem art1_263_meewerken (v : Bool) : art1_263_magAanwijzen false true = true ∧ art1_263_magAanwijzen true false = true ∧ art1_263_magAanwijzen false false = false ∧ art1_263_dwangmiddel false v = false ∧
    art1_263_dwangmiddel true v = !v := by cases v <;> decide

/-- Art. 1:264 lid 1, tweede zin (ook bij art. 1:265d lid 4): het verzoek "heeft geen schorsende kracht, tenzij de kinderrechter het tegendeel bepaalt". -/
@[artikel "1:264" 1, artikel "1:265d" 4]
def art1_264_geschorst (verzoekIngediend kinderrechterBepaaltSchorsing : Bool) : Bool := verzoekIngediend && kinderrechterBepaaltSchorsing

/-- Wie met een aanwijzing te maken heeft. -/
@[artikel "1:263" 2]
inductive Aanwijzingsvolger where
  | ouderMetGezag
  | minderjarige
  | ander
  deriving DecidableEq, Repr

/-- Een schriftelijke aanwijzing en wat er daarna mee gebeurde. -/
@[artikel "1:263" 2, artikel "1:264" 1, artikel "1:265" 1]
structure SchriftelijkeAanwijzing where
  onderdelen : List String
  /-- Art. 1:264 lid 1: wat de kinderrechter vervallen heeft verklaard, "geheel of gedeeltelijk". -/
  vervallen : List String := []
  /-- Art. 1:265 lid 1: wat de instelling heeft ingetrokken, "geheel of gedeeltelijk". -/
  ingetrokken : List String := []
  verzoekIngediend : Bool := false
  kinderrechterBepaaltSchorsing : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:263 lid 2: de ouders met gezag en de minderjarige "volgen een schriftelijke aanwijzing op": wat zij op dit moment moeten naleven. -/
@[artikel "1:263" 2, artikel "1:264" 1, artikel "1:265" 1]
def SchriftelijkeAanwijzing.opTeVolgen (a : SchriftelijkeAanwijzing) (wie : Aanwijzingsvolger) : List String :=
  if wie == .ander || art1_264_geschorst a.verzoekIngediend a.kinderrechterBepaaltSchorsing then [] else a.onderdelen.filter fun o => !(a.vervallen.contains o || a.ingetrokken.contains o)

/-- **Wie een aanwijzing aanvecht, moet haar intussen opvolgen**, tenzij de kinderrechter anders bepaalt. Vervalt een deel, dan blijft de rest staan. Een ouder zonder gezag is niet gebonden. -/
theorem art1_263_lid2_opvolgen :
    let a : SchriftelijkeAanwijzing := { onderdelen := ["naar school brengen", "huisbezoek toelaten"], verzoekIngediend := true }
    a.opTeVolgen .ouderMetGezag = a.onderdelen ∧ a.opTeVolgen .minderjarige = a.onderdelen ∧ a.opTeVolgen .ander = [] ∧ ({ a with kinderrechterBepaaltSchorsing := true } : SchriftelijkeAanwijzing).opTeVolgen .ouderMetGezag = [] ∧
      ({ a with vervallen := ["huisbezoek toelaten"] } : SchriftelijkeAanwijzing).opTeVolgen .ouderMetGezag = ["naar school brengen"] ∧
      ({ a with ingetrokken := ["naar school brengen"] } : SchriftelijkeAanwijzing).opTeVolgen .ouderMetGezag = ["huisbezoek toelaten"] := by decide

/-- Art. 1:265 lid 1: intrekken door de instelling kan "op verzoek van degene aan wie de aanwijzing is gericht" en "wegens gewijzigde omstandigheden". Ook dit verzoek wordt schriftelijk gedaan (art. 1:265k lid 1). -/
@[artikel "1:265" 1, artikel "1:265k" 1]
def art1_265_lid1_magIntrekken (verzoekVanGeadresseerde omstandighedenGewijzigd : Bool) (schriftelijk : Bool := true) : Bool := verzoekVanGeadresseerde && omstandighedenGewijzigd && schriftelijk

/-- **Dat de instelling van verkeerde gegevens uitging, is voor art. 1:265 niet genoeg**; daarvoor staat de weg naar de kinderrechter open (art. 1:264). Een omgangsregeling kan om die reden wel worden gewijzigd (art. 1:265g lid 2). -/
theorem art1_265_lid1_alleenOmstandigheden (v : Bool) : art1_265_lid1_magIntrekken v false = false ∧ art1_265_lid1_magIntrekken false v = false ∧ art1_265_lid1_magIntrekken true true = true ∧ wijzigingsgrond false true = true := by
  cases v <;> decide

/-- Art. 1:265 lid 2 en 1:265d lid 3: de instelling beslist "schriftelijk en binnen twee weken na ontvangst van het verzoek". -/
@[artikel "1:265" 2, artikel "1:265d" 3]
def art1_265_lid2_opTijd (ontvangen beslist : Dag) (schriftelijk : Bool := true) : Bool :=
  schriftelijk && decide (ontvangen ≤ beslist) && (AlgemeneTermijnenwet.einddag ontvangen (.weken 2)).any fun e => decide (beslist ≤ e)

/-- Art. 1:265 lid 4 en 1:265d lid 4: is het verzoek op deze dag afgewezen doordat een schriftelijke beslissing uitblijft? "Het niet of niet tijdig nemen van een beslissing [...] staat gelijk met afwijzing van het verzoek." Dat verzoek moet
wel schriftelijk zijn gedaan (art. 1:265k lid 1). -/
@[artikel "1:265" 2, artikel "1:265" 4, artikel "1:265d" 3, artikel "1:265d" 4, artikel "1:265k" 1]
def art1_265_geldtAlsAfgewezen (ontvangen op : Dag) (beslist : Option Dag) (verzoekSchriftelijk : Bool := true) : Bool :=
  verzoekSchriftelijk && (AlgemeneTermijnenwet.einddag ontvangen (.weken 2)).any (fun e => decide (e < op)) && !beslist.any (fun b => decide (b ≤ op))

/-- **Een mondelinge toezegging telt niet als beslissing.** Op een verzoek van 2 januari 2024 moet de instelling uiterlijk op 16 januari schriftelijk beslissen; op 17 januari geldt het als afgewezen. -/
theorem art1_265_lid2_schriftelijk (o b : Dag) : art1_265_lid2_opTijd o b false = false ∧ art1_265_lid2_opTijd (Datum.nr ⟨2024, 1, 2⟩) (Datum.nr ⟨2024, 1, 16⟩) = true ∧
    art1_265_lid2_opTijd (Datum.nr ⟨2024, 1, 2⟩) (Datum.nr ⟨2024, 1, 17⟩) = false ∧ art1_265_geldtAlsAfgewezen (Datum.nr ⟨2024, 1, 2⟩) (Datum.nr ⟨2024, 1, 16⟩) none = false ∧
    art1_265_geldtAlsAfgewezen (Datum.nr ⟨2024, 1, 2⟩) (Datum.nr ⟨2024, 1, 17⟩) none = true := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Een beslissing op de dag van het verzoek is op tijd, en vanaf de dag dat er alsnog wordt beslist geldt het verzoek niet meer als afgewezen.** -/
theorem art1_265_lid4_alsnog : let o := Datum.nr ⟨2024, 1, 2⟩; let b := Datum.nr ⟨2024, 1, 26⟩
    art1_265_lid2_opTijd o o = true ∧ art1_265_geldtAlsAfgewezen o (b - 1) (some b) = true ∧ art1_265_geldtAlsAfgewezen o b (some b) = false := by decide +kernel

/-- Waartegen iemand bij de kinderrechter opkomt. -/
@[artikel "1:264" 1, artikel "1:265" 3, artikel "1:265" 4, artikel "1:265d" 4, artikel "1:265f" 2]
inductive Aanvechting where
  /-- Art. 1:264 en 1:265f lid 2: een aanwijzing of een beperking van het contact, verzonden of uitgereikt op deze dag. -/
  | aanwijzing (verzonden : Dag)
  /-- Art. 1:265 lid 3 en 4 en 1:265d lid 4: de afwijzing van een verzoek aan de instelling. `beslist`: de dag waarop haar schriftelijke beslissing is verzonden of uitgereikt. -/
  | verzoekAanInstelling (ontvangen : Dag) (beslist : Option Dag) (verzoekSchriftelijk : Bool := true)
  deriving DecidableEq, Repr

/-- De laatste dag van de twee weken na een beslissing (een mondeling verzoek gold niet als afgewezen, dus daarna telt altijd de gewone termijn): gewoonlijk "met ingang van de dag na die waarop de beslissing is verzonden of uitgereikt" (art. 1:264 lid 3). Beslist de instelling pas na haar eigen termijn ("alsnog"), dan "met ingang van de dag waarop"
(art. 1:265 lid 4), dus een dag eerder. `none`: er is nog geen beslissing en de termijn loopt door. -/
@[artikel "1:264" 3, artikel "1:265" 3, artikel "1:265" 4, artikel "1:265d" 4, artikel "1:265f" 2]
def Aanvechting.laatsteDag : Aanvechting → Option Dag
  | .aanwijzing d => AlgemeneTermijnenwet.einddag d (.weken 2)
  | .verzoekAanInstelling _ none _ => none
  | .verzoekAanInstelling o (some b) schriftelijk => AlgemeneTermijnenwet.einddag (if art1_265_lid2_opTijd o b || !schriftelijk then b else b - 1) (.weken 2)

/-- Is er op deze dag iets om tegen op te komen: een aanwijzing, een beslissing, of een afwijzing doordat de beslissing uitblijft? -/
@[artikel "1:264" 1, artikel "1:265" 4, artikel "1:265d" 4]
def Aanvechting.aanwezig (a : Aanvechting) (op : Dag) : Bool := match a with
  | .aanwijzing d => decide (d ≤ op)
  | .verzoekAanInstelling o b s => b.any (fun b => decide (b ≤ op)) || art1_265_geldtAlsAfgewezen o op b s

/-- Art. 1:264 lid 3 en 4 en 1:265 lid 3 en 4: is het verzoek aan de kinderrechter ontvankelijk? Er moet iets aan te vechten zijn, en de twee weken mogen niet voorbij zijn, tenzij de verzoeker "redelijkerwijs niet geoordeeld kan worden in verzuim te zijn
geweest". -/
@[artikel "1:264" 1, artikel "1:264" 3, artikel "1:264" 4, artikel "1:265" 3, artikel "1:265" 4, artikel "1:265d" 4, artikel "1:265f" 2]
def art1_264_ontvankelijk (a : Aanvechting) (verzoek : Dag) (verzuimVerschoonbaar : Bool := false) : Bool :=
  a.aanwezig verzoek && (verzuimVerschoonbaar || a.laatsteDag.all fun e => decide (verzoek ≤ e))

/-- Een verzoek tegen een aanwijzing van vrijdag 26 januari 2024 kan tot en met 9 februari, een dag later niet meer. -/
theorem art1_264_voorbeeld : let a := Aanvechting.aanwijzing (Datum.nr ⟨2024, 1, 26⟩)
    art1_264_ontvankelijk a (Datum.nr ⟨2024, 2, 9⟩) = true ∧ art1_264_ontvankelijk a (Datum.nr ⟨2024, 2, 10⟩) = false ∧ art1_264_ontvankelijk a (Datum.nr ⟨2024, 2, 10⟩) true = true := by decide +kernel

/-- **Beslist de instelling te laat, dan heeft de ouder een dag minder.** Zij had op het verzoek van 2 januari 2024 uiterlijk op 16 januari moeten beslissen en doet dat op 26 januari. Art. 1:265 lid 4 telt die dag zelf mee, zodat 8 februari de laatste dag is; na een
aanwijzing van dezelfde dag is dat 9 februari (art. 1:264 lid 3). -/
theorem art1_265_lid4_dagEerder : let a := Aanvechting.verzoekAanInstelling (Datum.nr ⟨2024, 1, 2⟩) (some (Datum.nr ⟨2024, 1, 26⟩))
    a.laatsteDag = some (Datum.nr ⟨2024, 2, 8⟩) ∧ art1_264_ontvankelijk a (Datum.nr ⟨2024, 2, 8⟩) = true ∧ art1_264_ontvankelijk a (Datum.nr ⟨2024, 2, 9⟩) = false ∧
      (Aanvechting.aanwijzing (Datum.nr ⟨2024, 1, 26⟩)).laatsteDag = some (Datum.nr ⟨2024, 2, 9⟩) ∧
      (Aanvechting.verzoekAanInstelling (Datum.nr ⟨2024, 1, 2⟩) (some (Datum.nr ⟨2024, 1, 26⟩)) false).laatsteDag = some (Datum.nr ⟨2024, 2, 9⟩) ∧
      (Aanvechting.verzoekAanInstelling (Datum.nr ⟨2024, 1, 15⟩) (some (Datum.nr ⟨2024, 1, 26⟩))).laatsteDag = some (Datum.nr ⟨2024, 2, 9⟩) := by decide +kernel

/-- **Naar de kinderrechter gaan kan pas als er is beslist of de twee weken van de instelling om zijn**, en zolang zij zwijgt kan het altijd nog. Tegen een aanwijzing die er nog niet is, kan niemand opkomen, ook niet met een goed excuus. -/
theorem art1_265_lid4_teVroeg (d v : Dag) (h : v < d) (e : Bool) : let a := Aanvechting.verzoekAanInstelling (Datum.nr ⟨2024, 1, 26⟩) none
    art1_264_ontvankelijk (.aanwijzing d) v e = false ∧ art1_264_ontvankelijk a (Datum.nr ⟨2024, 1, 26⟩) = false ∧ art1_264_ontvankelijk a (Datum.nr ⟨2024, 2, 9⟩) = false ∧ art1_264_ontvankelijk a (Datum.nr ⟨2024, 2, 10⟩) = true ∧
      art1_264_ontvankelijk a (Datum.nr ⟨2025, 2, 10⟩) = true := by
  refine ⟨by simp [art1_264_ontvankelijk, Aanvechting.aanwezig, Nat.not_le.mpr h], by decide +kernel⟩

/-- **Wie de instelling alleen mondeling om intrekking vraagt, kan haar zwijgen niet als afwijzing aanvechten.** Beslist zij toch schriftelijk, dan kan het wel. -/
theorem art1_265k_mondeling (o v d : Dag) (h : d ≤ v) (g a : Bool) : art1_265_geldtAlsAfgewezen o v none false = false ∧ art1_264_ontvankelijk (.verzoekAanInstelling o none false) v = false ∧
    (Aanvechting.verzoekAanInstelling o (some d) false).aanwezig v = true ∧ art1_265_lid1_magIntrekken g a false = false := by
  simp [art1_265_geldtAlsAfgewezen, art1_264_ontvankelijk, Aanvechting.aanwezig, art1_265_lid1_magIntrekken, h]

/-- Art. 1:264 lid 2 (ook via art. 1:265 lid 3 en 1:265d lid 4): bij het verzoek wordt "de beslissing van de gecertificeerde instelling overgelegd". Blijft een beslissing uit, dan valt er niets over te leggen. -/
@[artikel "1:264" 2, artikel "1:265" 3, artikel "1:265d" 4]
def Aanvechting.beslissingOverleggen (a : Aanvechting) (verzoek : Dag) : Bool := match a with
  | .aanwijzing _ => true
  | .verzoekAanInstelling _ b _ => b.any fun b => decide (b ≤ verzoek)

/-- **Wie tegen het zwijgen van de instelling opkomt, hoeft geen beslissing mee te sturen.** -/
theorem art1_264_lid2_zwijgen (o d v : Dag) : (Aanvechting.verzoekAanInstelling o none).beslissingOverleggen v = false ∧ (Aanvechting.aanwijzing d).beslissingOverleggen v = true ∧
    (Aanvechting.verzoekAanInstelling o (some v)).beslissingOverleggen v = true := by simp [Aanvechting.beslissingOverleggen]

/-! ## Uithuisplaatsing (art. 1:265a–1:265k) -/

/-- Welke machtiging er is. -/
@[artikel "1:265b" 1, artikel "1:265b" 3]
inductive Plaatsingsmachtiging where
  /-- Die van art. 1:265b lid 1. -/
  | gewoon
  /-- Een machtiging voor een gesloten accommodatie (art. 6.1.2 lid 1 Jeugdwet). -/
  | gesloten
  /-- Een spoedmachtiging daarvoor (art. 6.1.3 lid 1 Jeugdwet). -/
  | geslotenSpoed
  deriving DecidableEq, Repr

/-- Art. 1:265i lid 3: weigert de rechter toestemming voor een verplaatsing, dan kan hij bepalen dat toezicht en machtiging "van kracht blijven voor ten hoogste een jaar". De laatste dag daarvan. -/
@[artikel "1:265i" 3]
def art1_265i_lid3_tot (weigering bepaald : Dag) : Dag := min bepaald (Kalender.jarenLater weigering 1)

/-- Wat de kinderrechter later over de duur van een machtiging beslist. -/
@[artikel "1:265c" 2, artikel "1:265d" 4, artikel "1:265i" 3]
inductive Machtigingsbeslissing where
  /-- Art. 1:265c lid 2: op dag `gegeven` verlengd tot en met `tot`. -/
  | verlenging (gegeven tot : Dag)
  /-- Art. 1:265d lid 4: de duur bekort, tot en met deze dag. -/
  | bekorting (tot : Dag)
  /-- Art. 1:265d lid 4: geheel ingetrokken met ingang van deze dag. -/
  | intrekking (vanaf : Dag)
  /-- Art. 1:265d lid 4: gedeeltelijk ingetrokken; de duur van de rest verandert niet. -/
  | gedeeltelijkeIntrekking
  /-- Art. 1:265i lid 3: bij een weigering op dag `weigering` bepaald dat zij tot en met `bepaald` van kracht blijft. -/
  | behoud (weigering bepaald : Dag)
  deriving DecidableEq, Repr

/-- Het nieuwe einde na een beslissing. Verlengen kan met ten hoogste een jaar, en alleen zolang de machtiging nog loopt; behoud maakt haar nooit korter. -/
@[artikel "1:265c" 2, artikel "1:265d" 4, artikel "1:265i" 3]
def Machtigingsbeslissing.nieuwEinde (b : Machtigingsbeslissing) (einde : Dag) : Dag := match b with
  | .verlenging gegeven tot => if decide (gegeven ≤ einde) && decide (einde < tot) then min tot (Kalender.jarenLater einde 1) else einde
  | .bekorting tot => min einde tot
  | .intrekking vanaf => min einde (vanaf - 1)
  | .gedeeltelijkeIntrekking => einde
  | .behoud weigering bepaald => if weigering ≤ einde then max einde (art1_265i_lid3_tot weigering bepaald) else einde

/-- Een machtiging tot uithuisplaatsing. -/
@[artikel "1:265a", artikel "1:265b" 1, artikel "1:265b" 3, artikel "1:265c" 1, artikel "1:265c" 2, artikel "1:265c" 3]
structure Uithuisplaatsing where
  machtiging : Dag
  /-- De laatste dag volgens de eerste beschikking. -/
  tot : Dag
  /-- De dag waarop het kind uit huis is geplaatst. -/
  uitgevoerd : Option Dag := none
  soort : Plaatsingsmachtiging := .gewoon
  /-- Art. 1:265c lid 1, tweede zin: is zij "gelijktijdig" met een voorlopige ondertoezichtstelling verleend, de laatste dag daarvan. -/
  voorlopigTot : Option Dag := none
  /-- Latere beslissingen van de kinderrechter, de oudste voorop. -/
  beslissingen : List Machtigingsbeslissing := []
  /-- De laatste dag van de ondertoezichtstelling, als die is geëindigd. De machtiging is voor de instelling "die belast is met de uitvoering" daarvan (art. 1:265b lid 1) en eindigt mee; een machtiging voor
  gesloten jeugdhulp niet. -/
  toezichtTot : Option Dag := none
  /-- Bij een spoedmachtiging: de dag waarop is beslist op het verzoek om een machtiging (art. 6.1.12 lid 2 Jeugdwet). -/
  beslistOp : Option Dag := none
  /-- Bij gesloten jeugdhulp: de dag waarop de instelling heeft bepaald dat verblijf anders dan bij een pleegouder "niet langer nodig is" (art. 6.1.12 lid 4 Jeugdwet). -/
  verblijfNietNodigOp : Option Dag := none
  /-- Art. 1:265d lid 1: de eerste dag dat de plaatsing door de instelling is beëindigd. -/
  beeindigdOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:265b lid 1: de grond: noodzakelijk voor de verzorging en opvoeding of voor onderzoek. Er moet een ondertoezichtstelling lopen, want de machtiging gaat naar de instelling die daarmee is belast. -/
@[artikel "1:265b" 1]
def art1_265b_grond (ondertoezichtstelling noodzakelijkOpvoeding noodzakelijkOnderzoek : Bool) : Bool := ondertoezichtstelling && (noodzakelijkOpvoeding || noodzakelijkOnderzoek)

/-- De uiterste dag van de eerste beschikking. Art. 1:265c lid 1: ten hoogste een jaar (gekozen lezing: tot en met dezelfde datum een jaar later), waarbij de tijd tijdens een voorlopige ondertoezichtstelling (hoogstens drie maanden, art. 1:257 lid 2) niet
meetelt. Voor gesloten jeugdhulp bepaalt art. 6.1.12 lid 2 Jeugdwet de duur: "ten hoogste één jaar" zonder die uitzondering (gekozen lezing), en voor een spoedmachtiging tot er op het verzoek om een machtiging is beslist, "doch ten hoogste vier weken"; op
de dag van die beslissing geldt zij nog. -/
@[artikel "1:265c" 1, artikel "1:265b" 3]
def Uithuisplaatsing.uiterste (u : Uithuisplaatsing) : Dag := match u.soort with
  | .geslotenSpoed => let vierWeken := u.machtiging + weken 4; u.beslistOp.elim vierWeken (min vierWeken)
  | .gesloten => Kalender.jarenLater u.machtiging 1
  | .gewoon => Kalender.jarenLater (match u.voorlopigTot with
      | some v => max u.machtiging (min v (Kalender.maandenLater u.machtiging 3))
      | none => u.machtiging) 1

/-- De laatste dag van de machtiging, na alle latere beslissingen. Een spoedmachtiging wordt niet verlengd of in stand gehouden: zij duurt "ten hoogste vier weken". Eindigt het toezicht, dan eindigt een gewone machtiging ook. Een machtiging
voor gesloten jeugdhulp kan ook rusten op voogdij van een instelling (art. 6.1.2 lid 3 Jeugdwet) en eindigt niet met het toezicht (gekozen lezing); zij "vervalt" wel zodra de instelling bepaalt dat verblijf niet meer nodig is (art. 6.1.12 lid 4 Jeugdwet). -/
@[artikel "1:265c" 1, artikel "1:265c" 2, artikel "1:265d" 4]
def Uithuisplaatsing.einde (u : Uithuisplaatsing) : Dag :=
  let einde := (u.beslissingen.filter fun b => u.soort != .geslotenSpoed || !(b matches .verlenging _ _ | .behoud _ _)).foldl (fun e b => b.nieuwEinde e) (min u.tot u.uiterste)
  if u.soort == .gewoon then u.toezichtTot.elim einde (min einde) else u.verblijfNietNodigOp.elim einde fun d => min einde (d - 1)

/-- Art. 1:265c: geldt de machtiging op deze dag? Zij "vervalt indien deze na verloop van drie maanden niet ten uitvoer is gelegd" (lid 3; voor gesloten jeugdhulp art. 6.1.12 lid 3 Jeugdwet). -/
@[artikel "1:265c" 1, artikel "1:265c" 2, artikel "1:265c" 3]
def Uithuisplaatsing.geldtOp (u : Uithuisplaatsing) (op : Dag) : Bool :=
  decide (u.machtiging ≤ op) && decide (op ≤ u.einde) &&
    (decide (op ≤ Kalender.maandenLater u.machtiging 3) || u.uitgevoerd.any fun d => decide (d ≤ Kalender.maandenLater u.machtiging 3))

/-- Art. 1:265a en 1:265b lid 3: mag het kind op grond van deze machtiging dag en nacht buiten het gezin worden geplaatst? Voor een gesloten accommodatie is "een machtiging als bedoeld in genoemde artikelleden" van de Jeugdwet nodig. Die geldt voor art. 1:265a ook
als gewone machtiging, en bij een kind onder toezicht zelfs als machtiging van art. 1:265b (art. 6.1.2 lid 6 Jeugdwet). -/
@[artikel "1:265a", artikel "1:265b" 3]
def Uithuisplaatsing.magPlaatsen (u : Uithuisplaatsing) (op : Dag) (geslotenAccommodatie : Bool) : Bool := u.geldtOp op && (!geslotenAccommodatie || u.soort != .gewoon)

/-- Is het kind op deze dag met de machtiging uit huis geplaatst? -/
@[artikel "1:265c" 3, artikel "1:265d" 1, artikel "1:265f" 1]
def Uithuisplaatsing.uitHuisOp (u : Uithuisplaatsing) (op : Dag) : Bool := u.geldtOp op && u.uitgevoerd.any (fun d => decide (d ≤ op)) && u.beeindigdOp.all fun d => decide (op < d)

/-- **Een machtiging op de plank vervalt na drie maanden**, ook als de rechter haar voor een jaar gaf. Is er wel op tijd uitgevoerd, dan blijft zij gelden, tot en met dezelfde datum een jaar later. -/
theorem art1_265c_plank :
    let u (d : Option Dag) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2023, 11, 8⟩, tot := Datum.nr ⟨2025, 11, 8⟩, uitgevoerd := d }
    let uit := u (some (Datum.nr ⟨2024, 1, 15⟩))
    (u none).geldtOp (Datum.nr ⟨2024, 2, 8⟩) = true ∧ (u none).geldtOp (Datum.nr ⟨2024, 2, 9⟩) = false ∧ uit.geldtOp (Datum.nr ⟨2024, 2, 9⟩) = true ∧
      uit.geldtOp (Datum.nr ⟨2024, 11, 8⟩) = true ∧ uit.geldtOp (Datum.nr ⟨2024, 11, 9⟩) = false := by decide +kernel

/-- **Op de dag van de machtiging mag het kind al uit huis, en precies drie maanden later kan de plaatsing nog beginnen; een dag later niet meer.** -/
theorem art1_265c_lid3_grens :
    let u (d : Datum) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2023, 11, 8⟩, tot := Datum.nr ⟨2024, 11, 8⟩, uitgevoerd := some d.nr }
    (u ⟨2023, 11, 8⟩).uitHuisOp (Datum.nr ⟨2023, 11, 8⟩) = true ∧ (u ⟨2023, 11, 8⟩).geldtOp (Datum.nr ⟨2023, 11, 7⟩) = false ∧ (u ⟨2024, 2, 8⟩).geldtOp (Datum.nr ⟨2024, 6, 1⟩) = true ∧
      (u ⟨2024, 2, 9⟩).geldtOp (Datum.nr ⟨2024, 6, 1⟩) = false := by decide +kernel

/-- **Een uithuisplaatsing kan jaren duren, telkens met een jaar erbij, maar een verlopen machtiging wordt niet meer verlengd.** Na een bekorting of intrekking door de kinderrechter houdt zij eerder op. -/
theorem art1_265c_lid2_telkens :
    let u (b : List Machtigingsbeslissing) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2023, 11, 8⟩, tot := Datum.nr ⟨2024, 11, 8⟩, uitgevoerd := some (Datum.nr ⟨2023, 11, 10⟩), beslissingen := b }
    let v := Machtigingsbeslissing.verlenging (Datum.nr ⟨2024, 10, 20⟩) (Datum.nr ⟨2027, 1, 1⟩)
    (u []).geldtOp (Datum.nr ⟨2024, 12, 1⟩) = false ∧ (u [v]).geldtOp (Datum.nr ⟨2024, 12, 1⟩) = true ∧ (u [v]).einde = Datum.nr ⟨2025, 11, 8⟩ ∧
      (u [.verlenging (Datum.nr ⟨2024, 11, 9⟩) (Datum.nr ⟨2025, 6, 1⟩)]).geldtOp (Datum.nr ⟨2024, 12, 1⟩) = false ∧ (u [v, .intrekking (Datum.nr ⟨2024, 12, 1⟩)]).geldtOp (Datum.nr ⟨2024, 12, 1⟩) = false ∧
      (u [v, .intrekking (Datum.nr ⟨2024, 12, 1⟩)]).geldtOp (Datum.nr ⟨2024, 11, 30⟩) = true ∧ (u [v, .bekorting (Datum.nr ⟨2024, 11, 30⟩)]).einde = Datum.nr ⟨2024, 11, 30⟩ ∧
      (u [v, .gedeeltelijkeIntrekking]).einde = (u [v]).einde := by decide +kernel

/-- **Weigert de kinderrechter een verplaatsing en houdt hij de machtiging in stand, dan geldt zij door, maar hoogstens een jaar vanaf de weigering**, ook als hij langer bepaalt. Een al afgelopen machtiging herleeft niet en een langere wordt niet korter. -/
theorem art1_265i_lid3_behoud :
    let u (w b : Datum) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2023, 3, 1⟩, tot := Datum.nr ⟨2024, 3, 1⟩, uitgevoerd := some (Datum.nr ⟨2023, 3, 1⟩), beslissingen := [.behoud w.nr b.nr] }
    (u ⟨2024, 2, 9⟩ ⟨2025, 6, 1⟩).einde = Datum.nr ⟨2025, 2, 9⟩ ∧ (u ⟨2024, 2, 9⟩ ⟨2024, 6, 1⟩).geldtOp (Datum.nr ⟨2024, 6, 1⟩) = true ∧ (u ⟨2024, 3, 1⟩ ⟨2024, 6, 1⟩).einde = Datum.nr ⟨2024, 6, 1⟩ ∧
      (u ⟨2024, 3, 2⟩ ⟨2024, 6, 1⟩).einde = Datum.nr ⟨2024, 3, 1⟩ ∧ (u ⟨2024, 2, 9⟩ ⟨2024, 2, 20⟩).einde = Datum.nr ⟨2024, 3, 1⟩ := by decide +kernel

/-- Een verlenging binnen de grens van een jaar, gegeven voor de machtiging afliep, werkt tot en met de bepaalde dag. -/
theorem art1_265c_lid2_jaar (g t e : Dag) (h : jaarverlenging g e t = true) : (Machtigingsbeslissing.verlenging g t).nieuwEinde e = t := by
  simp only [jaarverlenging, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [Machtigingsbeslissing.nieuwEinde, h.1.1, h.1.2, Nat.min_eq_left h.2]

/-- **Wie eerst voorlopig onder toezicht stond, kan met één machtiging langer dan een jaar uit huis zijn**, want de voorlopige maanden tellen niet mee. -/
theorem art1_265c_lid1_voorlopig :
    let u (v : Option Dag) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2024, 2, 9⟩, tot := Datum.nr ⟨2026, 1, 1⟩, voorlopigTot := v }
    (u none).einde = Datum.nr ⟨2025, 2, 9⟩ ∧ (u (some (Datum.nr ⟨2024, 5, 9⟩))).einde = Datum.nr ⟨2025, 5, 9⟩ ∧ (u (some (Datum.nr ⟨2024, 12, 1⟩))).einde = Datum.nr ⟨2025, 5, 9⟩ := by decide +kernel

/-- **Met een gewone machtiging mag een kind niet naar een gesloten instelling; met een gesloten machtiging mag het ook in een open groep wonen.** Een spoedmachtiging is na vier weken voorbij, ook als er een later einde in staat. -/
theorem art1_265b_lid3_gesloten :
    let u (s : Plaatsingsmachtiging) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2024, 3, 1⟩, tot := Datum.nr ⟨2025, 3, 1⟩, uitgevoerd := some (Datum.nr ⟨2024, 3, 1⟩), soort := s }
    let mrt := Datum.nr ⟨2024, 3, 20⟩; let jun := Datum.nr ⟨2024, 6, 1⟩
    (u .gewoon).magPlaatsen mrt true = false ∧ (u .gewoon).magPlaatsen mrt false = true ∧ (u .gesloten).magPlaatsen mrt true = true ∧ (u .gesloten).magPlaatsen mrt false = true ∧
      (u .geslotenSpoed).magPlaatsen mrt true = true ∧ (u .geslotenSpoed).magPlaatsen jun true = false ∧ (u .geslotenSpoed).einde = Datum.nr ⟨2024, 3, 29⟩ ∧ (u .gesloten).magPlaatsen jun true = true := by decide +kernel

/-- **Is verblijf niet meer nodig, dan kan een kind niet met dezelfde machtiging opnieuw worden opgesloten**; een gewone machtiging blijft dan bestaan. Een spoedmachtiging houdt op zodra de kinderrechter over de gewone machtiging beslist, ook als hij die weigert, en ook zij vervalt als verblijf niet meer nodig is. Voor een
gesloten machtiging telt voorlopig toezicht gewoon mee in het jaar. -/
theorem art1_265b_lid3_vervalt :
    let u (s : Plaatsingsmachtiging) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2024, 3, 1⟩, tot := Datum.nr ⟨2026, 3, 1⟩, uitgevoerd := some (Datum.nr ⟨2024, 3, 1⟩), soort := s }
    let apr := Datum.nr ⟨2024, 4, 1⟩; let weg (s : Plaatsingsmachtiging) : Uithuisplaatsing := { u s with verblijfNietNodigOp := some apr }
    let spoed : Uithuisplaatsing := { u .geslotenSpoed with beslistOp := some (Datum.nr ⟨2024, 3, 10⟩) }
    ({ u .geslotenSpoed with verblijfNietNodigOp := some (Datum.nr ⟨2024, 3, 10⟩) } : Uithuisplaatsing).einde = Datum.nr ⟨2024, 3, 9⟩ ∧ (weg .gesloten).magPlaatsen apr true = false ∧ (weg .gesloten).magPlaatsen (apr - 1) true = true ∧ (weg .gewoon).magPlaatsen apr false = true ∧ spoed.magPlaatsen (Datum.nr ⟨2024, 3, 10⟩) true = true ∧
      spoed.magPlaatsen (Datum.nr ⟨2024, 3, 11⟩) true = false ∧ ({ u .geslotenSpoed with beslistOp := some apr } : Uithuisplaatsing).einde = Datum.nr ⟨2024, 3, 29⟩ ∧
      ({ u .gesloten with voorlopigTot := some (Datum.nr ⟨2024, 6, 1⟩) } : Uithuisplaatsing).einde = Datum.nr ⟨2025, 3, 1⟩ ∧
      ({ u .geslotenSpoed with beslissingen := [.verlenging (Datum.nr ⟨2024, 3, 20⟩) (Datum.nr ⟨2024, 6, 1⟩)] } : Uithuisplaatsing).einde = Datum.nr ⟨2024, 3, 29⟩ ∧
      ({ u .geslotenSpoed with beslissingen := [.behoud (Datum.nr ⟨2024, 3, 20⟩) (Datum.nr ⟨2025, 3, 1⟩)] } : Uithuisplaatsing).einde = Datum.nr ⟨2024, 3, 29⟩ := by decide +kernel

/-- **Wordt het toezicht opgeheven, dan is een gewone machtiging niets meer waard**, hoe lang zij ook nog had geduurd. Een machtiging of spoedmachtiging voor gesloten jeugdhulp loopt door, bijvoorbeeld als de instelling die het toezicht had voogd wordt. -/
theorem art1_265b_zonderToezicht (u : Uithuisplaatsing) (t op : Dag) (g : Bool) (h : t < op) : ({ u with toezichtTot := some t, soort := .gewoon } : Uithuisplaatsing).magPlaatsen op g = false ∧
    ({ u with toezichtTot := some t, soort := .gesloten } : Uithuisplaatsing).einde = ({ u with toezichtTot := none, soort := .gesloten } : Uithuisplaatsing).einde ∧
    ({ u with toezichtTot := some t, soort := .geslotenSpoed } : Uithuisplaatsing).einde = ({ u with toezichtTot := none, soort := .geslotenSpoed } : Uithuisplaatsing).einde := by
  have he : ({ u with toezichtTot := some t, soort := .gewoon } : Uithuisplaatsing).einde ≤ t := Nat.min_le_right _ _
  refine ⟨?_, rfl, rfl⟩
  simp [Uithuisplaatsing.magPlaatsen, Uithuisplaatsing.geldtOp, Nat.not_le.mpr (Nat.lt_of_le_of_lt he h)]

/-- Art. 1:265d lid 1: de instelling kan de plaatsing beëindigen als zij niet meer nodig is en het belang van het kind zich niet verzet. Gekozen lezing: niet zolang
zij volgens art. 1:265i lid 3 "gehouden" is de plaatsing uit te voeren (`gehouden`, zie `art1_265i_lid3_moetPlaatsen`). Andere lezing: deze bevoegdheid blijft ernaast bestaan. -/
@[artikel "1:265d" 1]
def art1_265d_magBeeindigen (nogNoodzakelijk belangVerzet gehouden : Bool) : Bool := !nogNoodzakelijk && !belangVerzet && !gehouden

/-- **Een plaatsing alleen voor onderzoek kan, maar alleen bij een kind dat onder toezicht staat.** Is het onderzoek klaar, dan kan de instelling het kind naar huis laten gaan, tenzij dat tegen zijn belang is. -/
theorem art1_265b_onderzoek (o n b : Bool) : art1_265b_grond true false true = true ∧ art1_265b_grond false o n = false ∧ art1_265b_grond true false false = false ∧ art1_265d_magBeeindigen false b false = !b ∧
    art1_265d_magBeeindigen true b false = false := by cases o <;> cases n <;> cases b <;> decide

/-- Art. 1:265d lid 2: wat de instelling kan worden gevraagd. -/
@[artikel "1:265d" 2]
inductive Plaatsingsverzoek where
  /-- Onder a. -/
  | beeindigen
  /-- Onder b. -/
  | bekorten
  /-- Onder c: afzien van een toegestane wijziging van de verblijfplaats; `toestemming265i`: de kinderrechter gaf daarvoor al toestemming. -/
  | afzienVanVerplaatsing (toestemming265i : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:265d lid 2: kan deze persoon dit "wegens gewijzigde omstandigheden" aan de instelling verzoeken? Het zijn dezelfde personen die volgens lid 4 naar de kinderrechter kunnen. Het verzoek is schriftelijk (art. 1:265k lid 1). -/
@[artikel "1:265d" 2, artikel "1:265d" 4, artikel "1:265k" 1]
def Plaatsingsverzoek.kan (v : Plaatsingsverzoek) (p : Jeugdpartij) (omstandighedenGewijzigd : Bool) (schriftelijk : Bool := true) : Bool :=
  Kinderrechtbesluit.intrekkingUithuisplaatsing.rechtstreeks p && omstandighedenGewijzigd && schriftelijk && match v with
    | .beeindigen | .bekorten => true
    | .afzienVanVerplaatsing toestemming => !toestemming

/-- **Ook pleegouders en een vader zonder gezag bij wie het kind woont, kunnen vragen het kind niet te verplaatsen; een ouder zonder gezag bij wie het niet woont, niet.** Heeft de kinderrechter de verplaatsing al goedgekeurd, dan kan niemand de instelling vragen ervan af te zien. -/
theorem art1_265d_lid2_wie (v : Plaatsingsverzoek) (p : Jeugdpartij) (j g : Bool) : Plaatsingsverzoek.beeindigen.kan (.verzorger j) true = true ∧ (Plaatsingsverzoek.afzienVanVerplaatsing false).kan (.verzorger j) true = true ∧
    (Plaatsingsverzoek.afzienVanVerplaatsing false).kan (.ouderZonderGezag true) true = true ∧ art1_262b_ontvankelijk (.ouderZonderGezag true) false = true ∧ art1_262b_ontvankelijk (.ouderZonderGezag false) j = false ∧
    v.kan (.ouderZonderGezag false) g = false ∧ (Plaatsingsverzoek.afzienVanVerplaatsing true).kan p g = false ∧ v.kan p false = false ∧ v.kan p g false = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [Plaatsingsverzoek.kan], by simp [Plaatsingsverzoek.kan], by simp [Plaatsingsverzoek.kan]⟩

/-- Art. 1:265e lid 1: welk deel van het gezag de instelling kan krijgen. -/
@[artikel "1:265e" 1]
inductive Gezagsdeel where
  | aanmeldingOnderwijs
  | medischeToestemming (leeftijd : Nat) (kanBelangenWaarderen : Bool)
  | aanvraagVerblijfsvergunning
  deriving DecidableEq, Repr

/-- Art. 1:265e lid 1 onder b, 1:265h en 1:268 lid 1 onder b: voor welk kind een behandeling onder deze artikelen valt: jonger dan twaalf, of twaalf of ouder en "niet in staat [...] tot een redelijke waardering van zijn belangen ter zake". Of voor een ouder kind naast zijn
eigen toestemming ook die van de ouders nodig is, regelt art. 7:450 lid 2. -/
@[artikel "1:265e" 1, artikel "1:265h" 1, artikel "1:265h" 2, artikel "1:268" 1]
def medischOnderVervanging (leeftijd : Nat) (kanBelangenWaarderen : Bool) : Bool := decide (leeftijd < 12) || !kanBelangenWaarderen

/-- Art. 1:265e lid 1: kan de instelling dit deel van het gezag krijgen? Dat kan "bij de verlening van de machtiging tot uithuisplaatsing en ook nadat deze machtiging is verleend", voor zover noodzakelijk voor de uitvoering van het toezicht. Wie erom vraagt: `Kinderrechtbesluit.gedeeltelijkGezag`. -/
@[artikel "1:265e" 1]
def Gezagsdeel.kan (g : Gezagsdeel) (noodzakelijkVoorUitvoering : Bool) (machtiging : Option Uithuisplaatsing) (op : Dag) : Bool := noodzakelijkVoorUitvoering && machtiging.any (·.geldtOp op) && match g with
  | .aanmeldingOnderwijs | .aanvraagVerblijfsvergunning => true
  | .medischeToestemming l k => medischOnderVervanging l k

/-- **Zolang het kind thuis mag wonen, houden de ouders het hele gezag.** Zonder machtiging tot uithuisplaatsing kan de instelling het niet eens bij een school aanmelden. -/
theorem art1_265e_zonderMachtiging (g : Gezagsdeel) (n : Bool) (op : Dag) : g.kan n none op = false ∧
    Gezagsdeel.aanmeldingOnderwijs.kan true (some { machtiging := Datum.nr ⟨2024, 1, 9⟩, tot := Datum.nr ⟨2024, 7, 9⟩ }) (Datum.nr ⟨2024, 2, 9⟩) = true := by
  refine ⟨by simp [Gezagsdeel.kan], by decide +kernel⟩

/-- Art. 1:265e lid 2: "niet langer dan die van de verleende machtiging tot uithuisplaatsing". -/
@[artikel "1:265e" 2]
def art1_265e_duurGeldig (gezagsdeelTot : Dag) (u : Uithuisplaatsing) : Bool := decide (gezagsdeelTot ≤ u.einde)

/-- Art. 1:265e lid 3: "telkens met ten hoogste een jaar verlengen"; lid 2 blijft de grens. -/
@[artikel "1:265e" 2, artikel "1:265e" 3]
def art1_265e_lid3_verlengd (gegeven tot nieuwTot : Dag) (u : Uithuisplaatsing) : Bool := jaarverlenging gegeven tot nieuwTot && art1_265e_duurGeldig nieuwTot u

/-- **Eerst moet de machtiging worden verlengd, dan pas het gezag van de instelling.** Meer dan een jaar erbij kan niet, ook niet als de machtiging langer loopt. -/
theorem art1_265e_lid3_eerstMachtiging :
    let u (b : List Machtigingsbeslissing) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2024, 1, 9⟩, tot := Datum.nr ⟨2025, 1, 9⟩, beslissingen := b }
    let m := Datum.nr ⟨2025, 1, 9⟩; let v := Machtigingsbeslissing.verlenging (Datum.nr ⟨2024, 12, 9⟩) (Datum.nr ⟨2026, 1, 9⟩)
    art1_265e_duurGeldig m (u []) = true ∧ art1_265e_lid3_verlengd m m (Datum.nr ⟨2025, 6, 1⟩) (u []) = false ∧ art1_265e_lid3_verlengd m m (Datum.nr ⟨2025, 6, 1⟩) (u [v]) = true ∧
      art1_265e_lid3_verlengd (m + 1) m (Datum.nr ⟨2025, 6, 1⟩) (u [v]) = false ∧ art1_265e_lid3_verlengd (Datum.nr ⟨2024, 6, 1⟩) (Datum.nr ⟨2024, 6, 1⟩) (Datum.nr ⟨2025, 12, 1⟩) (u [v]) = false := by decide +kernel

/-- Art. 1:265e lid 4 en 5: wijzigen "wegens gewijzigde omstandigheden", op verzoek van wie de beslissing ook zelf kon vragen. -/
@[artikel "1:265e" 4, artikel "1:265e" 5]
def art1_265e_lid4_wijzigen (door : Jeugdpartij) (instellingVraagtNiet omstandighedenGewijzigd : Bool) : Bool := Kinderrechtbesluit.gedeeltelijkGezag.magVerzoeken door instellingVraagtNiet && omstandighedenGewijzigd

/-- **De ouder die een deel van zijn gezag kwijt is, kan de wijziging daarvan niet zelf vragen.** Pleegouders kunnen dat wel, als de instelling het niet doet. -/
theorem art1_265e_lid4_nietDeOuder (n g j : Bool) : art1_265e_lid4_wijzigen .ouderMetGezag n g = false ∧ art1_265e_lid4_wijzigen (.verzorger j) true true = true ∧ art1_265e_lid4_wijzigen (.verzorger j) false g = false ∧
    art1_265e_lid4_wijzigen .gecertificeerdeInstelling n false = false := by cases n <;> cases g <;> cases j <;> decide

/-- Art. 1:265h: de kinderrechter vervangt op verzoek van de instelling de toestemming van de ouder met gezag. `noodzakelijkTegenErnstigGevaar`: de behandeling is "noodzakelijk om ernstig gevaar voor diens gezondheid af te wenden"; `geweigerd`: die ouder weigert zijn
toestemming. -/
@[artikel "1:265h" 1, artikel "1:265h" 2]
def art1_265h_vervangbaar (leeftijd : Nat) (kanBelangenWaarderen noodzakelijkTegenErnstigGevaar geweigerd : Bool) : Bool :=
  medischOnderVervanging leeftijd kanBelangenWaarderen && noodzakelijkTegenErnstigGevaar && geweigerd

/-- **Voor een oordeelkundig kind van twaalf of ouder neemt niemand langs deze weg de toestemming over**, ook niet als zijn leven in gevaar is: de kinderrechter niet (art. 1:265h) en de instelling niet (art. 1:265e lid 1 onder b). -/
theorem art1_265h_oordeelkundig (l : Nat) (h : 12 ≤ l) (e g n : Bool) (u : Option Uithuisplaatsing) (op : Dag) :
    art1_265h_vervangbaar l true e g = false ∧ (Gezagsdeel.medischeToestemming l true).kan n u op = false := by
  have : ¬ l < 12 := by omega
  simp [art1_265h_vervangbaar, Gezagsdeel.kan, medischOnderVervanging, this]

/-- Art. 1:265f lid 1: contact tussen kind en ouder met gezag beperken kan de instelling alleen "voor zover noodzakelijk in verband met de uithuisplaatsing" en "voor de duur daarvan". Lid 2: het geldt als schriftelijke aanwijzing, zie `Aanvechting.aanwijzing`. -/
@[artikel "1:265f" 1]
def art1_265f_contactBeperken (u : Uithuisplaatsing) (op : Dag) (noodzakelijk ouderMetGezag : Bool) : Bool := u.uitHuisOp op && noodzakelijk && ouderMetGezag

/-- **Een machtiging alleen is geen reden om het contact te beperken**: het kind moet echt uit huis zijn, en als de instelling de plaatsing beëindigt, houdt de beperking op. -/
theorem art1_265f_alleenUitHuis (op : Dag) (n o : Bool) (u : Uithuisplaatsing) (b : Dag) (h : b ≤ op) : art1_265f_contactBeperken { u with uitgevoerd := none } op n o = false ∧
    art1_265f_contactBeperken { u with beeindigdOp := some b } op n o = false ∧
    art1_265f_contactBeperken { machtiging := Datum.nr ⟨2023, 11, 8⟩, tot := Datum.nr ⟨2024, 11, 8⟩, uitgevoerd := some (Datum.nr ⟨2023, 12, 1⟩) } (Datum.nr ⟨2023, 12, 1⟩) true true = true := by
  refine ⟨by simp [art1_265f_contactBeperken, Uithuisplaatsing.uitHuisOp], by simp [art1_265f_contactBeperken, Uithuisplaatsing.uitHuisOp, Nat.not_lt.mpr h], by decide +kernel⟩

/-- Art. 1:265f lid 2: op een ontvankelijk verzoek tegen de beperking kan de kinderrechter niet alleen vervallen verklaren, maar ook zelf "een zodanige regeling [...] vaststellen als hem in het belang van de minderjarige wenselijk voorkomt". -/
@[artikel "1:265f" 2]
def art1_265f_lid2_regelingVaststellen (door : Jeugdpartij) (a : Aanvechting) (verzoek : Dag) (verzuimVerschoonbaar wenselijkVoorKind : Bool) : Bool :=
  Kinderrechtbesluit.vervallenAanwijzing.magVerzoeken door false && art1_264_ontvankelijk a verzoek verzuimVerschoonbaar && wenselijkVoorKind

/-- **Een kind van twaalf kan zelf vragen om meer contact met zijn ouders, en de kinderrechter kan dan een eigen regeling maken**, maar alleen als het verzoek binnen twee weken komt. -/
theorem art1_265f_lid2_kind : let a := Aanvechting.aanwijzing (Datum.nr ⟨2024, 1, 26⟩)
    art1_265f_lid2_regelingVaststellen .minderjarige a (Datum.nr ⟨2024, 2, 9⟩) false true = true ∧ art1_265f_lid2_regelingVaststellen .minderjarige a (Datum.nr ⟨2024, 2, 10⟩) false true = false ∧
      art1_265f_lid2_regelingVaststellen .ouderZonderGezag a (Datum.nr ⟨2024, 2, 9⟩) false true = false := by decide +kernel

/-- Art. 1:265g lid 1: "voor de duur van de ondertoezichtstelling" kan de kinderrechter op verzoek van de instelling een regeling over zorg of omgang vaststellen of wijzigen, "voor zover dit in het belang van de minderjarige noodzakelijk is". -/
@[artikel "1:265g" 1]
def art1_265g_lid1_kan (toezichtLoopt : Bool) (door : Jeugdpartij) (noodzakelijkVoorKind : Bool) : Bool := toezichtLoopt && Kinderrechtbesluit.omgangsregeling.magVerzoeken door false && noodzakelijkVoorKind

/-- Art. 1:265g lid 2: zolang het toezicht loopt wijzigen als de omstandigheden nadien zijn gewijzigd of van onjuiste of onvolledige gegevens is uitgegaan. Daarna geldt de regeling als een van art. 1:253a of 1:377a (lid 3) en volgt wijziging de regels daarvoor
(gekozen lezing). -/
@[artikel "1:265g" 2, artikel "1:265g" 3]
def art1_265g_lid2_wijzigen (toezichtLoopt : Bool) (door : Jeugdpartij) (omstandighedenGewijzigd onjuisteGegevens : Bool) : Bool :=
  toezichtLoopt && Kinderrechtbesluit.wijzigingOmgangsregeling.magVerzoeken door false && wijzigingsgrond omstandighedenGewijzigd onjuisteGegevens

/-- **Een ouder kan de regeling van de kinderrechter niet vragen, maar wel laten wijzigen.** De instelling krijgt haar alleen als het kind haar nodig heeft; dat zij handig is, volstaat niet. -/
theorem art1_265g_ouder (t n : Bool) : art1_265g_lid1_kan t .ouderMetGezag n = false ∧ art1_265g_lid2_wijzigen true .ouderMetGezag false true = true ∧ art1_265g_lid2_wijzigen true .omgangsgerechtigde true false = true ∧
    art1_265g_lid2_wijzigen true .ouderMetGezag false false = false ∧ art1_265g_lid1_kan true .gecertificeerdeInstelling n = n ∧ art1_265g_lid1_kan false .gecertificeerdeInstelling n = false ∧
    art1_265g_lid2_wijzigen false .gecertificeerdeInstelling t n = false := by cases t <;> cases n <;> decide

/-- Art. 1:265g lid 1: welke regeling de kinderrechter vaststelt. -/
@[artikel "1:265g" 1]
inductive Toezichtsregeling where
  /-- "Een verdeling van de zorg- en opvoedingstaken". -/
  | zorgverdeling
  /-- "Een regeling inzake de uitoefening van het recht op omgang". -/
  | omgang
  deriving DecidableEq, Repr

/-- Als wat een regeling geldt. -/
@[artikel "1:265g" 1, artikel "1:265g" 3]
inductive Regelingsstatus where
  | tijdensToezicht
  /-- Een regeling als bedoeld in art. 1:253a lid 2 onder a. -/
  | zorgregeling253a
  /-- Een regeling als bedoeld in art. 1:377a lid 2. -/
  | omgangsregeling377a
  deriving DecidableEq, Repr

/-- Art. 1:265g lid 3: na het toezicht loopt de regeling door: een zorgverdeling als die van art. 1:253a, een omgangsregeling als die van art. 1:377a. -/
@[artikel "1:265g" 3]
def art1_265g_status (toezichtLoopt : Bool) (r : Toezichtsregeling) : Regelingsstatus := if toezichtLoopt then .tijdensToezicht else match r with
  | .zorgverdeling => .zorgregeling253a
  | .omgang => .omgangsregeling377a

/-- **De regeling vervalt niet met het toezicht.** Welke regels daarna gelden, hangt af van wat er is geregeld en niet van wie erom vraagt. -/
theorem art1_265g_lid3_looptDoor (r : Toezichtsregeling) : art1_265g_status true r = .tijdensToezicht ∧ art1_265g_status false r ≠ .tijdensToezicht ∧ art1_265g_status false .omgang = .omgangsregeling377a ∧
    art1_265g_status false .zorgverdeling = .zorgregeling253a := by cases r <;> decide

/-- Art. 1:265i lid 1 en 2: na een jaar in een pleeggezin heeft de instelling toestemming van de rechter nodig om het kind te verplaatsen; die wordt alleen geweigerd als dat voor het kind nodig is. -/
@[artikel "1:265i" 1, artikel "1:265i" 2]
def art1_265i_magVerplaatsen (sinds op : Datum) (toestemmingKinderrechter : Bool) : Bool := !pleegjaar sinds op || toestemmingKinderrechter

/-- Art. 1:265i lid 3, tweede zin: bepaalde de kinderrechter bij de weigering dat de machtiging `u` van kracht blijft (`Machtigingsbeslissing.behoud`), dan is de instelling zolang "gehouden" haar ten uitvoer te leggen. Was zij al vervallen, of trekt de kinderrechter haar daarna in of
bekort hij haar (art. 1:265d lid 4), dan valt er niets meer uit te voeren. -/
@[artikel "1:265i" 3]
def art1_265i_lid3_moetPlaatsen (u : Uithuisplaatsing) (op : Dag) : Bool :=
  u.geldtOp op && u.beslissingen.any fun
    | .behoud weigering bepaald => decide (weigering ≤ op) && decide (op ≤ art1_265i_lid3_tot weigering bepaald)
    | _ => false

/-- **Weigert de kinderrechter een verplaatsing, dan kan de instelling het kind niet alsnog naar huis laten gaan**: zij moet de plaatsing een jaar lang uitvoeren als de rechter dat bepaalt. Een machtiging die bij de weigering al was afgelopen, hoeft zij niet uit te
voeren, en na een latere intrekking of bekorting houdt de plicht op. Voor het eerste jaar in het pleeggezin om is, had zij geen toestemming nodig. -/
theorem art1_265i_weigering :
    let u (tot : Datum) (b : List Machtigingsbeslissing) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2023, 3, 1⟩, tot := tot.nr, uitgevoerd := some (Datum.nr ⟨2023, 3, 1⟩), beslissingen := b }
    let behoud := Machtigingsbeslissing.behoud (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2026, 1, 1⟩)
    let moet (tot : Datum) (b : List Machtigingsbeslissing) (dagen : List Datum) := dagen.map fun op => art1_265i_lid3_moetPlaatsen (u tot b) op.nr
    moet ⟨2024, 3, 1⟩ [behoud] [⟨2024, 2, 8⟩, ⟨2024, 2, 9⟩, ⟨2025, 2, 9⟩, ⟨2025, 2, 10⟩] = [false, true, true, false] ∧ moet ⟨2024, 2, 8⟩ [behoud] [⟨2024, 6, 1⟩] = [false] ∧ moet ⟨2024, 3, 1⟩ [] [⟨2024, 2, 9⟩] = [false] ∧
      moet ⟨2024, 3, 1⟩ [behoud, .verlenging (Datum.nr ⟨2025, 2, 1⟩) (Datum.nr ⟨2025, 8, 1⟩)] [⟨2025, 2, 9⟩, ⟨2025, 2, 10⟩] = [true, false] ∧
      moet ⟨2024, 3, 1⟩ [behoud, .intrekking (Datum.nr ⟨2024, 6, 1⟩)] [⟨2024, 5, 31⟩, ⟨2024, 6, 1⟩, ⟨2024, 8, 1⟩] = [true, false, false] ∧
      moet ⟨2024, 3, 1⟩ [behoud, .bekorting (Datum.nr ⟨2024, 7, 1⟩)] [⟨2024, 7, 1⟩, ⟨2024, 7, 2⟩] = [true, false] ∧
      art1_265i_magVerplaatsen ⟨2023, 2, 9⟩ ⟨2024, 2, 9⟩ false = false ∧ art1_265i_magVerplaatsen ⟨2023, 2, 9⟩ ⟨2024, 2, 8⟩ false = true ∧
      [(⟨2024, 2, 8⟩ : Datum), ⟨2024, 2, 9⟩, ⟨2025, 2, 9⟩, ⟨2025, 2, 10⟩].map (fun op => art1_265d_magBeeindigen false false (art1_265i_lid3_moetPlaatsen (u ⟨2024, 3, 1⟩ [behoud]) op.nr)) = [true, false, false, true] := by decide +kernel

/-- Art. 1:265j: uiterste dag waarop de instelling de raad inlicht: twee maanden voor het einde (niet verlengen, of verlengen na twee jaar), een maand voor een tussentijdse beëindiging. -/
@[artikel "1:265j" 1, artikel "1:265j" 2, artikel "1:265j" 3]
inductive Raadsmelding where
  | nietVerlengen
  | tussentijdsBeeindigen
  | verlengenNaTweeJaar
  deriving DecidableEq, Repr

def Raadsmelding.maandenVooraf : Raadsmelding → Nat
  | .tussentijdsBeeindigen => 1
  | _ => 2

/-- Is op tijd gemeld? "Uiterlijk" zoveel maanden "voor het verstrijken van de duur" of voor het voorgenomen tijdstip van beëindiging, dus teruggerekend vanaf die dag (`Kalender.maandenEerder`). -/
@[artikel "1:265j" 1, artikel "1:265j" 2, artikel "1:265j" 3]
def Raadsmelding.opTijd (r : Raadsmelding) (melding einde : Dag) : Bool := decide (melding ≤ Kalender.maandenEerder einde r.maandenVooraf)

/-- **Loopt het toezicht op 28 februari af, dan moet de raad het voor het einde van 28 december weten**; oudejaarsdag is te laat. Een tussentijdse beëindiging kan een maand tevoren worden gemeld. -/
theorem art1_265j_terugrekenen : let e := Datum.nr ⟨2025, 2, 28⟩
    Raadsmelding.nietVerlengen.opTijd (Datum.nr ⟨2024, 12, 28⟩) e = true ∧ Raadsmelding.nietVerlengen.opTijd (Datum.nr ⟨2024, 12, 29⟩) e = false ∧
      Raadsmelding.verlengenNaTweeJaar.opTijd (Datum.nr ⟨2024, 12, 31⟩) e = false ∧ Raadsmelding.tussentijdsBeeindigen.opTijd (Datum.nr ⟨2025, 1, 28⟩) e = true := by decide +kernel

/-- Art. 1:265j lid 1 en 2: de melding gebeurt "onder overlegging van een verslag" van het verloop van het toezicht of de uithuisplaatsing. Bij het voornemen om na twee jaar te verlengen (lid 3) vraagt de tekst dat niet. -/
@[artikel "1:265j" 1, artikel "1:265j" 2, artikel "1:265j" 3]
def Raadsmelding.voldoet (r : Raadsmelding) (melding einde : Dag) (metVerslag : Bool) : Bool := r.opTijd melding einde && (metVerslag || r == .verlengenNaTweeJaar)

/-- **Wie wil stoppen, legt verslag af aan de raad**; wie na twee jaar wil doorgaan, vraagt hem om advies. -/
theorem art1_265j_verslag (m e : Dag) : Raadsmelding.nietVerlengen.voldoet m e false = false ∧ Raadsmelding.tussentijdsBeeindigen.voldoet m e false = false ∧
    Raadsmelding.verlengenNaTweeJaar.voldoet m e false = Raadsmelding.verlengenNaTweeJaar.opTijd m e := by simp [Raadsmelding.voldoet]

/-- Art. 1:265j lid 3: heeft "een ondertoezichtstelling met uithuisplaatsing twee jaar of langer" geduurd, dan hoort bij het verlengingsverzoek een advies van de raad. Gekozen lezing: toezicht en uithuisplaatsing hebben allebei twee jaar geduurd. `uitHuisSinds`: sinds wanneer
het kind uit huis is. -/
@[artikel "1:265j" 3]
def art1_265j_adviesNodig (toezichtSinds : Dag) (uitHuisSinds : Option Dag) (verzoek : Dag) : Bool := uitHuisSinds.any fun u => decide (Kalender.jarenLater (max toezichtSinds u) 2 ≤ verzoek)

/-- **Een kind dat al jaren onder toezicht staat maar net uit huis is, heeft nog geen advies van de raad nodig.** -/
theorem art1_265j_tweeJaar : let t := Datum.nr ⟨2020, 1, 1⟩; let v := Datum.nr ⟨2024, 2, 9⟩
    art1_265j_adviesNodig t (some (Datum.nr ⟨2024, 2, 2⟩)) v = false ∧ art1_265j_adviesNodig t none v = false ∧ art1_265j_adviesNodig t (some (Datum.nr ⟨2022, 2, 9⟩)) v = true ∧
      art1_265j_adviesNodig t (some (Datum.nr ⟨2022, 2, 10⟩)) v = false := by decide +kernel

/-- Staat deze beslissing in afdeling 4 (ondertoezichtstelling)? Beëindiging, schorsing en herstel van het gezag staan in afdeling 5 en gaan naar de rechtbank. -/
@[artikel "1:265k" 1]
def Kinderrechtbesluit.inAfdeling4 (b : Kinderrechtbesluit) : Bool := b != .beeindigingGezag && b != .herstelGezag

/-- Art. 1:265k lid 1, eerste zin: verzoeken op grond van afdeling 4 "worden schriftelijk gedaan". Voor afdeling 5 zegt dit lid niets. De verzoeken aan de instelling: `art1_265_lid1_magIntrekken` en `Plaatsingsverzoek.kan`. -/
@[artikel "1:265k" 1]
def art1_265k_vormGoed (b : Kinderrechtbesluit) (schriftelijk : Bool) : Bool := !b.inAfdeling4 || schriftelijk

/-- Heeft de verzoeker een advocaat nodig? Art. 1:265k lid 1: aan de kinderrechter niet, behalve voor een geschil over de uitvoering (art. 1:262b). Lid 4: de instelling nooit. In afdeling 5 geldt de hoofdregel dat een advocaat het verzoekschrift ondertekent (art. 278
lid 3 Rv); de raad is vrijgesteld door art. 1:243 lid 4 en het openbaar ministerie door art. 43 lid 2 Rv. -/
@[artikel "1:265k" 1, artikel "1:265k" 4]
def art1_265k_advocaatNodig (b : Kinderrechtbesluit) (p : Jeugdpartij) : Bool := match p with
  | .gecertificeerdeInstelling | .openbaarMinisterie => false
  | .raad => !art1_243_zonderAdvocaat 14 false
  | _ => b == .geschilUitvoering || !b.inAfdeling4

/-- **Een kind van twaalf kan zonder advocaat een aanwijzing aanvechten, maar niet een geschil over de uitvoering voorleggen.** -/
theorem art1_265k_kind : art1_265k_advocaatNodig .vervallenAanwijzing .minderjarige = false ∧ art1_265k_advocaatNodig .geschilUitvoering .minderjarige = true := by decide

/-- **Een ouder die zijn gezag terug wil en pleegouders die het gezag willen laten beëindigen, hebben een advocaat nodig; de raad niet.** -/
theorem art1_265k_afdeling5 (j s : Bool) : art1_265k_advocaatNodig .herstelGezag .ouderZonderGezag = true ∧ art1_265k_advocaatNodig .beeindigingGezag (.verzorger j) = true ∧
    art1_265k_advocaatNodig .beeindigingGezag .raad = false ∧ art1_265k_advocaatNodig .beeindigingGezag .openbaarMinisterie = false ∧ art1_265k_vormGoed .opheffingToezicht s = s := by cases j <;> cases s <;> decide

/-- Art. 1:265k lid 2: wat de instelling meestuurt. -/
@[artikel "1:265k" 2]
inductive Toezichtsstuk where
  /-- Het plan van art. 4.1.3 Jeugdwet. -/
  | plan
  | verslagVerloop
  deriving DecidableEq, Repr

/-- Art. 1:265k lid 2 en 3: dient de instelling een verzoek in of wordt zij opgeroepen, dan stuurt zij "bij het verzoekschrift of onverwijld na de oproep" plan en verslag aan de kinderrechter, en ook aan de raad. -/
@[artikel "1:265k" 2, artikel "1:265k" 3]
def art1_265k_stukkenCompleet (aanKinderrechter aanRaad : List Toezichtsstuk) : Bool := [Toezichtsstuk.plan, .verslagVerloop].all fun s => aanKinderrechter.contains s && aanRaad.contains s

/-- Art. 1:265k lid 4: verzoeken die de instelling "ter uitvoering van haar taak" doet, worden kosteloos behandeld, en grossen, afschriften en uittreksels krijgt zij vrij van alle kosten. -/
@[artikel "1:265k" 4]
def art1_265k_kosteloos (p : Jeugdpartij) (terUitvoeringVanTaak : Bool) : Bool := p == .gecertificeerdeInstelling && terUitvoeringVanTaak

/-- **Alleen de instelling procedeert volgens dit artikel gratis, maar zij moet dan ook de raad van alle stukken voorzien.** -/
theorem art1_265k_instelling (l : List Toezichtsstuk) (t : Bool) : art1_265k_kosteloos .gecertificeerdeInstelling true = true ∧ art1_265k_kosteloos .ouderMetGezag t = false ∧ art1_265k_stukkenCompleet l [] = false ∧
    art1_265k_stukkenCompleet [.plan, .verslagVerloop] [.plan, .verslagVerloop] = true ∧ art1_265k_stukkenCompleet [.plan] [.plan, .verslagVerloop] = false := by
  refine ⟨rfl, rfl, by simp [art1_265k_stukkenCompleet], by decide, by decide⟩

vereist WetboekVanBurgerlijkeRechtsvordering art "278" lid 3 voor art1_265k_advocaatNodig omdat "een advocaat ondertekent het verzoekschrift aan de rechtbank"
vereist WetboekVanBurgerlijkeRechtsvordering art "43" lid 2 voor art1_265k_advocaatNodig omdat "het openbaar ministerie treedt op zonder advocaat"
vereist Jeugdwet art "4.1.3" voor art1_263_magAanwijzen omdat "art. 1:263 lid 1 en 1:265k lid 2: het plan van de gecertificeerde instelling"
vereist Jeugdwet art "4.2.1" voor art1_262b_ontvankelijk omdat "art. 1:262b: de klachtregeling"
vereist Jeugdwet art "6.1.2" lid 1 voor Uithuisplaatsing.magPlaatsen omdat "art. 1:265b lid 3: machtiging gesloten jeugdhulp"
vereist Jeugdwet art "6.1.3" lid 1 voor Uithuisplaatsing.magPlaatsen omdat "art. 1:265b lid 3: spoedmachtiging gesloten jeugdhulp"
vereist Jeugdwet art "6.1.12" lid 2 voor Uithuisplaatsing.uiterste omdat "art. 1:265b lid 3: de duur van een machtiging voor gesloten jeugdhulp"

/-! ## Schorsing en beëindiging van gezag (art. 1:266–1:278) -/

/-- Art. 1:266 lid 2: schorsing staat niet in de weg aan beëindiging, maar de gronden van lid 1 blijven nodig. -/
@[artikel "1:266" 1, artikel "1:266" 2]
def art1_266_ouder (f : Beeindigingsfeiten) (_geschorst : Bool) : Bool := art1_266_327_kanBeeindigen .ouderlijkGezag f

/-- **Een schorsing is geen opstap en geen beletsel**: ook daarna moet een van de gronden van lid 1 er echt zijn, en een vermoeden is dan niet meer genoeg. -/
theorem art1_266_lid2_geschorst (f : Beeindigingsfeiten) (g : Bool) : art1_266_ouder f true = art1_266_ouder f false ∧ art1_266_ouder ⟨true, false, false, false⟩ g = false ∧
    art1_266_ouder ⟨true, true, false, false⟩ g = true ∧ art1_266_ouder ⟨false, false, true, false⟩ g = true := ⟨rfl, rfl, rfl, rfl⟩

/-- Wat de rechtbank over het gezag beslist als zij in plaats daarvan toezicht overweegt. -/
@[artikel "1:267a", artikel "1:269"]
inductive Gezagsuitkomst where
  /-- Zij beslist op een verzoek tot beëindiging. -/
  | beeindiging (toegewezen : Bool)
  /-- Zij beslist over schorsing (art. 1:268). -/
  | schorsing (uitgesproken : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:267a: de rechtbank "die een verzoek tot beëindiging van het gezag afwijst", kan zelf onder toezicht stellen; art. 1:269: ook "in plaats van schorsing". De grond van art. 1:255 moet er zijn. -/
@[artikel "1:267a", artikel "1:269"]
def art1_267a_toezichtInPlaatsVan (g : Gezagsuitkomst) (f : Toezichtsfeiten) : Bool := f.grond && match g with
  | .beeindiging toegewezen => !toegewezen
  | .schorsing uitgesproken => !uitgesproken

/-- **Beëindigt of schorst de rechtbank het gezag, dan geven art. 1:267a en 1:269 haar niet ook nog de ondertoezichtstelling**: die komt in plaats daarvan, en alleen op de gewone grond. -/
theorem art1_267a_inPlaatsVan (f : Toezichtsfeiten) : art1_267a_toezichtInPlaatsVan (.beeindiging true) f = false ∧ art1_267a_toezichtInPlaatsVan (.schorsing true) f = false ∧
    art1_267a_toezichtInPlaatsVan (.beeindiging false) f = f.grond ∧ art1_267a_toezichtInPlaatsVan (.schorsing false) f = f.grond := by simp [art1_267a_toezichtInPlaatsVan]

/-- Art. 1:268 lid 1: schorsing van het gezag: onder a op een spoedgrond, onder b als een ouder met gezag een behandeling weigert die nodig is om ernstig gevaar voor de gezondheid af te wenden (dezelfde voorwaarden als art. 1:265h). -/
@[artikel "1:268" 1]
def art1_268_kanSchorsen (s : Spoedgrond) (leeftijd : Nat) (kanBelangenWaarderen noodzakelijkTegenErnstigGevaar geweigerd : Bool) : Bool :=
  s.aanwezig || art1_265h_vervangbaar leeftijd kanBelangenWaarderen noodzakelijkTegenErnstigGevaar geweigerd

/-- Art. 1:268 lid 4 met art. 1:267 lid 2: heeft de raad het oordeel over een schorsing gevraagd, dan kan de rechtbank haar ambtshalve uitspreken, op de grond van art. 1:268 lid 1. -/
@[artikel "1:268" 4, artikel "1:267" 2]
def Oordeelsvraag.ambtshalveSchorsen (q : Oordeelsvraag) (raadVroeg : Bool) (s : Spoedgrond) (leeftijd : Nat) (kanBelangenWaarderen noodzakelijkTegenErnstigGevaar geweigerd : Bool) : Bool :=
  q.route == .schorsing && q.raadVraagtVoor.isSome && raadVroeg && art1_268_kanSchorsen s leeftijd kanBelangenWaarderen noodzakelijkTegenErnstigGevaar geweigerd

/-- **Voor een ambtshalve schorsing is een ernstig vermoeden genoeg**; dat het gezag kan worden beëindigd, hoeft nog niet vast te staan. -/
theorem art1_268_lid4_ambtshalve :
    let q (r : Oordeelsroute) : Oordeelsvraag := { route := r, onderzoekVan := .gecertificeerdeInstelling, mededeling := some (Datum.nr ⟨2024, 1, 24⟩), oordeelsverzoek := some (.gecertificeerdeInstelling, Datum.nr ⟨2024, 1, 26⟩) }
    (q .schorsing).ambtshalveSchorsen true ⟨true, true, true⟩ 13 true false false = true ∧ (q .schorsing).ambtshalveSchorsen false ⟨true, true, true⟩ 13 true false false = false ∧
      (q .schorsing).ambtshalveSchorsen true ⟨true, true, false⟩ 13 true false false = false ∧ (q .beeindigingGezag).ambtshalveSchorsen true ⟨true, true, true⟩ 13 true false false = false ∧
      (q .schorsing).ambtshalve true ⟨true, true, true⟩ true = false := by decide +kernel

/-- **Ook voor schorsing moet de maatregel zelf nodig zijn om de bedreiging weg te nemen.** Onder b hoeft er geen vermoeden te zijn dat het gezag wordt beëindigd: een weigering is genoeg, maar niet bij een oordeelkundig kind van twaalf. -/
theorem art1_268_lid1_noodzaak (v a g w : Bool) : art1_268_kanSchorsen ⟨v, a, false⟩ 12 true g w = false ∧ art1_268_kanSchorsen ⟨true, true, true⟩ 12 true g w = true ∧
    art1_268_kanSchorsen ⟨false, false, false⟩ 11 true true true = true ∧ art1_268_kanSchorsen ⟨v, a, false⟩ 11 true false w = false := by
  cases v <;> cases a <;> cases g <;> cases w <;> decide

/-- Art. 1:268 lid 1, aanhef: "geheel of gedeeltelijk" schorsen. -/
@[artikel "1:268" 1]
inductive Schorsingsomvang where
  | geheel
  | gedeeltelijk (delen : List Gezagsonderdeel)
  deriving DecidableEq, Repr

/-- Raakt de schorsing dit onderdeel van het gezag? -/
@[artikel "1:268" 1]
def Schorsingsomvang.raakt (s : Schorsingsomvang) (o : Gezagsonderdeel) : Bool := match s with
  | .geheel => true
  | .gedeeltelijk delen => delen.contains o

/-- Wie tijdens een schorsing of na een beëindiging het gezag heeft. -/
@[artikel "1:268" 2, artikel "1:268" 3, artikel "1:274" 1, artikel "1:275" 1]
inductive Opvolger where
  | andereOuder
  | voorlopigeVoogdijInstelling
  | voogd
  deriving DecidableEq, Repr

/-- Art. 1:268 lid 2 en 3: bij gezamenlijk gezag gaat de andere ouder alleen door, tenzij de kinderrechter een instelling met de voorlopige voogdij belast. Zijn beiden geschorst of had de ouder het gezag alleen, dan krijgt altijd een instelling de voorlopige voogdij. -/
@[artikel "1:268" 2, artikel "1:268" 3]
def art1_268_opvolger (gezamenlijk beideGeschorst instellingBelast : Bool) : Opvolger :=
  if gezamenlijk && !beideGeschorst && !instellingBelast then .andereOuder else .voorlopigeVoogdijInstelling

/-- Art. 1:268 lid 2 en 3: wie dit onderdeel van het gezag uitoefent zolang de schorsing duurt; `none`: de ouder zelf, want zijn gezag is in zoverre niet geschorst. -/
@[artikel "1:268" 1, artikel "1:268" 2, artikel "1:268" 3]
def art1_268_uitoefening (s : Schorsingsomvang) (o : Gezagsonderdeel) (gezamenlijk beideGeschorst instellingBelast : Bool) : Option Opvolger :=
  if s.raakt o then some (art1_268_opvolger gezamenlijk beideGeschorst instellingBelast) else none

/-- Art. 1:268 lid 2, tweede zin: belast de kinderrechter een instelling met de voorlopige voogdij, dan "is ook het gezag van deze ouder geschorst". -/
@[artikel "1:268" 2, artikel "1:268" 3]
def art1_268_lid2_andereGeschorst (gezamenlijk beideGeschorst instellingBelast : Bool) : Bool := gezamenlijk && (beideGeschorst || instellingBelast)

/-- Heeft de opvolger de bevoegdheden van een voogd? Art. 1:268 lid 3, tweede zin: de instelling met de voorlopige voogdij wel. De andere ouder houdt zijn ouderlijk gezag. -/
@[artikel "1:268" 3]
def Opvolger.bevoegdAlsVoogd : Opvolger → Bool
  | .andereOuder => false
  | .voorlopigeVoogdijInstelling | .voogd => true

/-- **Over wat geschorst is, heeft nooit een ouder gezag naast een instelling met voorlopige voogdij**: de andere ouder gaat alleen door, of zijn gezag is ook geschorst en de instelling heeft de bevoegdheden van een voogd. -/
theorem art1_268_nietNaastElkaar (s : Schorsingsomvang) (o : Gezagsonderdeel) (h : s.raakt o = true) (b i : Bool) : (art1_268_uitoefening s o true b i == some .andereOuder) = !art1_268_lid2_andereGeschorst true b i ∧
    (art1_268_opvolger true b i).bevoegdAlsVoogd = art1_268_lid2_andereGeschorst true b i ∧ (art1_268_opvolger false b i).bevoegdAlsVoogd = true := by
  rw [art1_268_uitoefening, h]; cases b <;> cases i <;> decide

/-- **Bij een gedeeltelijke schorsing houdt de ouder de rest van het gezag zelf.** -/
theorem art1_268_gedeeltelijk (g b i : Bool) : art1_268_uitoefening (.gedeeltelijk [.persoon]) .bewindOverVermogen g b i = none ∧ art1_268_uitoefening .geheel .bewindOverVermogen true false false = some .andereOuder ∧
    art1_268_uitoefening (.gedeeltelijk [.persoon]) .persoon false b i = some .voorlopigeVoogdijInstelling := by cases g <;> cases b <;> cases i <;> decide

/-- Hoe een verzoek tot beëindiging van het gezag tijdens de schorsing afloopt. -/
@[artikel "1:268" 5]
inductive Schorsingsafloop where
  /-- Toegewezen: vanaf deze dag is het gezag beëindigd en valt er niets meer te schorsen. -/
  | beeindigd (vanaf : Dag)
  /-- Afgewezen of ingetrokken: de eerste dag daarna. -/
  | zonderGevolg (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 1:268 lid 5: de schorsing "vervalt na verloop van drie maanden na de dag van de beschikking, tenzij voor het einde van deze termijn beëindiging van het gezag is verzocht"; de termijn is die van `art1_241_lid4_geldt`. Wordt het gezag beëindigd, dan is de schorsing voorbij. Wat er
gebeurt als het verzoek wordt afgewezen of ingetrokken, zegt de tekst niet. Gekozen lezing: dan eindigt de schorsing, maar niet voor de drie maanden om zijn. -/
@[artikel "1:268" 5]
def art1_268_lid5_geldt (beschikking op : Dag) (beeindigingVerzocht : Option Dag) (afloop : Option Schorsingsafloop) : Bool :=
  art1_241_lid4_geldt beschikking op beeindigingVerzocht (afloop.map fun
    | .beeindigd d => d
    | .zonderGevolg d => max d (Kalender.maandenLater beschikking 3 + 1))

/-- **Vraagt de raad op tijd beëindiging van het gezag, dan loopt de schorsing door tot daarover is beslist.** Komt het verzoek te laat, dan is zij voorbij. -/
theorem art1_268_lid5_tijdig : let b := Datum.nr ⟨2024, 1, 9⟩; let mei := Datum.nr ⟨2024, 5, 1⟩
    art1_268_lid5_geldt b (Datum.nr ⟨2024, 4, 9⟩) none none = true ∧ art1_268_lid5_geldt b mei none none = false ∧ art1_268_lid5_geldt b mei (some (Datum.nr ⟨2024, 4, 9⟩)) none = true ∧
      art1_268_lid5_geldt b mei (some (Datum.nr ⟨2024, 4, 10⟩)) none = false ∧ art1_268_lid5_geldt b mei (some (Datum.nr ⟨2024, 2, 1⟩)) (some (.zonderGevolg mei)) = false ∧
      art1_268_lid5_geldt b (Datum.nr ⟨2024, 3, 15⟩) (some (Datum.nr ⟨2024, 2, 1⟩)) (some (.zonderGevolg (Datum.nr ⟨2024, 3, 1⟩))) = true ∧
      art1_268_lid5_geldt b (Datum.nr ⟨2024, 3, 15⟩) (some (Datum.nr ⟨2024, 2, 1⟩)) (some (.beeindigd (Datum.nr ⟨2024, 3, 15⟩))) = false ∧
      art1_268_lid5_geldt b (Datum.nr ⟨2024, 4, 9⟩) (some (Datum.nr ⟨2024, 2, 1⟩)) (some (.zonderGevolg (Datum.nr ⟨2024, 3, 1⟩))) = true ∧
      art1_268_lid5_geldt b (Datum.nr ⟨2024, 4, 10⟩) (some (Datum.nr ⟨2024, 2, 1⟩)) (some (.zonderGevolg (Datum.nr ⟨2024, 3, 1⟩))) = false := by decide +kernel

/-- Art. 1:274 lid 1 en 2 en 1:275 lid 1: na een beëindiging. De ouder die geen gezag had, krijgt het alleen op verzoek en als de rechtbank het noodzakelijk vindt voor het kind; anders komt er een voogd. -/
@[artikel "1:274" 1, artikel "1:274" 2, artikel "1:275" 1]
def art1_274_opvolger (gezamenlijk beideBeeindigd andereOuderVraagt noodzakelijkVoorKind : Bool) : Opvolger :=
  if gezamenlijk then (if beideBeeindigd then .voogd else .andereOuder) else if andereOuderVraagt && noodzakelijkVoorKind then .andereOuder else .voogd

/-- **Na beëindiging van het gezag is de drempel voor de andere ouder hoger dan na overlijden of onbevoegdheid.** Bij beëindiging moet zijn gezag noodzakelijk zijn; na overlijden (art. 1:253g) en onbevoegdheid (art. 1:253q) volstaat dat het belang van het kind zich
niet verzet. -/
theorem art1_274_drempel (b : Belangenweging) (h : b.verzet = false) :
    art1_274_opvolger false false true false = .voogd ∧ art1_253q_gevolg false false true b = .andereOuderDoorRechter ∧ Gezagsverzoek.overlevendeOuder.toewijzen true b = true := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [art1_253q_gevolg, Gezagsverzoek.toets, Gezagstoets.toewijzen, h]
  · simp [Gezagsverzoek.toewijzen, Gezagsverzoek.toets, Gezagstoets.toewijzen, h]

/-- Art. 1:274 lid 3: een afwijzing kan later worden gewijzigd, op verzoek van die ouder en alleen om omstandigheden waarmee de rechter geen rekening kon houden. -/
@[artikel "1:274" 3]
def art1_274_wijzigen (verzoekOuder nieuweOmstandigheden : Bool) : Bool := verzoekOuder && nieuweOmstandigheden

/-- **Na een afwijzing krijgt de andere ouder alleen een nieuwe kans met iets nieuws, en alleen als hij er zelf om vraagt.** De gewone wijzigingsgrond van titel 14 is ruimer: daar volstaan ook onjuiste gegevens. -/
theorem art1_274_lid3_nieuw (v n : Bool) : art1_274_wijzigen v false = false ∧ art1_274_wijzigen false n = false ∧ art1_274_wijzigen true true = true ∧ wijzigingsgrond false true = true := by cases v <;> cases n <;> decide

/-- Art. 1:275 lid 2: "ieder die tot uitoefening van de voogdij bevoegd is, kan tijdens het onderzoek schriftelijk" vragen met de voogdij te worden belast. -/
@[artikel "1:275" 2]
def art1_275_lid2_kanVragen (bevoegd onderzoekLoopt schriftelijk : Bool) : Bool := bevoegd && onderzoekLoopt && schriftelijk

/-- **Een oom kan zich als voogd aanbieden, een zus van zeventien niet** (art. 1:246). Na het onderzoek is het te laat. -/
theorem art1_275_lid2_zus : art1_275_lid2_kanVragen (!art1_246_onbevoegd ⟨2006, 2, 10⟩ ⟨2024, 2, 9⟩) true true = false ∧ art1_275_lid2_kanVragen (!art1_246_onbevoegd ⟨1980, 1, 1⟩ ⟨2024, 2, 9⟩) true true = true ∧
    art1_275_lid2_kanVragen (!art1_246_onbevoegd ⟨1980, 1, 1⟩ ⟨2024, 2, 9⟩) false true = false ∧ art1_275_lid2_kanVragen (!art1_246_onbevoegd ⟨1980, 1, 1⟩ ⟨2024, 2, 9⟩) true false = false := by decide +kernel

/-- Art. 1:275 lid 3: vroegen de pleegouders de beëindiging, dan gaan zij voor als zij het kind bij hun verzoek al een jaar verzorgden en bevoegd zijn. -/
@[artikel "1:275" 3]
def art1_275_voorkeurPleegouders (opVerzoekPleegouders bevoegd : Bool) (sinds verzoek : Datum) : Bool := opVerzoekPleegouders && bevoegd && pleegjaar sinds verzoek

/-- **Pleegouders gaan alleen voor als zij zelf om de beëindiging vroegen**; deed de raad dat, dan hebben zij geen voorsprong, hoe lang het kind ook bij hen woont. -/
theorem art1_275_lid3_zelfGevraagd (b : Bool) (s v : Datum) : art1_275_voorkeurPleegouders false b s v = false ∧ art1_275_voorkeurPleegouders true true ⟨2023, 2, 9⟩ ⟨2024, 2, 9⟩ = true ∧
    art1_275_voorkeurPleegouders true true ⟨2023, 2, 10⟩ ⟨2024, 2, 9⟩ = false := by refine ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- Art. 1:276 lid 1: voerde de ouder het bewind over het vermogen van zijn kinderen, dan wordt hij "tevens veroordeeld tot het afleggen van rekening en verantwoording aan zijn opvolger in dit bewind". Aan wie; `none`: er is niets te verantwoorden. -/
@[artikel "1:276" 1]
def art1_276_lid1_rekeningAan (voerdeBewind : Bool) (opvolger : Opvolger) : Option Opvolger := if voerdeBewind then some opvolger else none

/-- **Ook tegenover de andere ouder moet de ouder die het bewind voerde, rekening en verantwoording afleggen**, en niet alleen tegenover een voogd. -/
theorem art1_276_lid1_andereOuder (v n : Bool) (o : Opvolger) : art1_276_lid1_rekeningAan true (art1_274_opvolger true false v n) = some .andereOuder ∧
    art1_276_lid1_rekeningAan true (art1_274_opvolger true true v n) = some .voogd ∧ art1_276_lid1_rekeningAan false o = none := ⟨rfl, rfl, rfl⟩

/-- Art. 1:276 lid 2: goederen die kinderen samen hebben. -/
@[artikel "1:276" 2]
structure Kindergoederen where
  goederenGemeen : Bool
  /-- Wie over elk van de kinderen het gezag heeft. -/
  gezagPerKind : List String
  verdeeld : Bool := false
  /-- De waarborgen die de rechtbank van de bewindvoerder verlangt, en die hij heeft gesteld. -/
  waarborgenVerlangd : List String := []
  waarborgenGesteld : List String := []
  deriving DecidableEq, Repr

/-- Art. 1:276 lid 2, eerste zin: komen kinderen met gemeenschappelijke goederen "onder het gezag van verschillende personen", dan kan de rechtbank een van dezen of een derde aanwijzen om "tot de verdeling" het bewind te voeren. -/
@[artikel "1:276" 2]
def Kindergoederen.kanAanwijzen (g : Kindergoederen) : Bool := g.goederenGemeen && !g.verdeeld && g.gezagPerKind.any fun a => g.gezagPerKind.any (· != a)

/-- Art. 1:276 lid 2, tweede zin: de aangewezen bewindvoerder stelt de waarborgen die de rechtbank van hem verlangt. -/
@[artikel "1:276" 2]
def Kindergoederen.waarborgenInOrde (g : Kindergoederen) : Bool := g.waarborgenVerlangd.all (g.waarborgenGesteld.contains ·)

/-- **Erven twee kinderen samen een huis en komt het ene bij de vader en het andere bij een voogd, dan kan er één bewindvoerder komen tot het is verdeeld.** Blijven zij bij dezelfde, dan niet. -/
theorem art1_276_lid2_tweeKinderen : let g : Kindergoederen := { goederenGemeen := true, gezagPerKind := ["vader", "voogd"], waarborgenVerlangd := ["hypotheek"] }
    g.kanAanwijzen = true ∧ ({ g with gezagPerKind := ["vader", "vader"] } : Kindergoederen).kanAanwijzen = false ∧ ({ g with verdeeld := true } : Kindergoederen).kanAanwijzen = false ∧
      ({ g with goederenGemeen := false } : Kindergoederen).kanAanwijzen = false ∧ g.waarborgenInOrde = false ∧ ({ g with waarborgenGesteld := ["hypotheek"] } : Kindergoederen).waarborgenInOrde = true ∧
      ({ g with waarborgenVerlangd := ["hypotheek", "borg"], waarborgenGesteld := ["hypotheek"] } : Kindergoederen).waarborgenInOrde = false := by decide

/-- Art. 1:276 lid 3, eerste zin: welke artikelen van Boek 1 voor dat bewind gelden: is de bewindvoerder een van de ouders, dan art. 1:253k en wat dat noemt, en anders paragraaf 10 van afdeling 6 (art. 1:337 tot en met 1:371a, `VoogdijBewind.lean`). -/
@[artikel "1:276" 3]
def art1_276_regels (bewindvoerderIsOuder : Bool) (artikelnummer : Nat) (lid : Nat := 0) : Bool :=
  if bewindvoerderIsOuder then art1_253k_vanToepassing artikelnummer lid else decide (337 ≤ artikelnummer && artikelnummer ≤ 371)

/-- **Een derde die het bewind voert, maakt een boedelbeschrijving zoals een voogd (art. 1:338); een ouder hoeft dat niet.** De machtiging van de kantonrechter (art. 1:345) hebben beiden nodig. -/
theorem art1_276_lid3_ouder : art1_276_regels false 338 = true ∧ art1_276_regels true 338 = false ∧ art1_276_regels true 345 = true ∧ art1_276_regels false 345 = true ∧ art1_276_regels false 372 = false ∧
    art1_276_regels false 336 = false ∧ art1_276_regels false 337 = true ∧ art1_276_regels false 371 = true := by decide

/-- Een rechtshandeling van een van de minderjarige deelgenoten. -/
@[artikel "1:276" 3]
structure Deelgenotenhandeling where
  /-- De handeling is volgens de gewone regels vernietigbaar, bijvoorbeeld omdat de minderjarige haar onbekwaam verrichtte. -/
  vernietigbaar : Bool := true
  /-- "Strekkend tot beheer of beschikking". -/
  beheerOfBeschikking : Bool
  /-- "Met betrekking tot de onder bewind staande goederen". -/
  goedOnderBewind : Bool
  deriving DecidableEq, Repr

/-- Art. 1:276 lid 3, tweede zin: voor zulke handelingen is de bewindvoerder "bij uitsluiting bevoegd tot vernietiging". Dat wijst aan wie het kan; een geldige handeling wordt er niet vernietigbaar door. `gewoonBevoegd`: degene kan volgens de gewone regels een beroep op
de vernietigbaarheid doen. -/
@[artikel "1:276" 3]
def Deelgenotenhandeling.magVernietigen (h : Deelgenotenhandeling) (isBewindvoerder gewoonBevoegd : Bool) : Bool :=
  h.vernietigbaar && if h.beheerOfBeschikking && h.goedOnderBewind then isBewindvoerder else gewoonBevoegd

/-- **Verkoopt een van de kinderen zijn deel, dan kan zijn eigen voogd dat niet meer vernietigen, alleen de bewindvoerder.** Voor een aankoop buiten het bewind verandert er niets, en een verkoop met de vereiste toestemming kan niemand vernietigen. -/
theorem art1_276_lid3_uitsluitend (g b o : Bool) : (⟨true, true, true⟩ : Deelgenotenhandeling).magVernietigen false g = false ∧ (⟨true, true, true⟩ : Deelgenotenhandeling).magVernietigen true g = true ∧
    (⟨true, true, false⟩ : Deelgenotenhandeling).magVernietigen b g = g ∧ (⟨true, false, true⟩ : Deelgenotenhandeling).magVernietigen b g = g ∧ (⟨false, o, true⟩ : Deelgenotenhandeling).magVernietigen b g = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:277 lid 2: is "ter gelegenheid van de beëindiging van het gezag het gezag aan de andere ouder [...] opgedragen"? Gekozen lezing: alleen als de rechtbank dat deed (art. 1:274 lid 2), niet als hij na gezamenlijk gezag vanzelf alleen doorging (lid 1). -/
@[artikel "1:277" 2]
def art1_277_lid2_opgedragen (gezamenlijk beideBeeindigd andereOuderVraagt noodzakelijkVoorKind : Bool) : Bool :=
  !gezamenlijk && art1_274_opvolger gezamenlijk beideBeeindigd andereOuderVraagt noodzakelijkVoorKind == .andereOuder

/-- Art. 1:277 lid 1 en 2: herstel van "de ouder wiens gezag is beëindigd". Wie nooit gezag had, valt er niet onder. Is het gezag aan de andere ouder opgedragen (`art1_277_lid2_opgedragen`) en vraagt de ouder het herstel "alleen", zonder de ander, dan is daarnaast een wijzigingsgrond nodig. -/
@[artikel "1:277" 1, artikel "1:277" 2]
def art1_277_herstel (belangKind duurzaamInStaat opgedragenAanAndere alleenVerzocht omstandighedenGewijzigd : Bool) (onjuisteGegevens : Bool := false) (gezagWasBeeindigd : Bool := true) : Bool :=
  gezagWasBeeindigd && belangKind && duurzaamInStaat && (!(opgedragenAanAndere && alleenVerzocht) || wijzigingsgrond omstandighedenGewijzigd onjuisteGegevens)

/-- **Is het gezag niet aan de andere ouder opgedragen, dan volstaan het belang van het kind en dat de ouder het duurzaam aankan.** Art. 1:277 noemt geen termijn waarbinnen hij erom moet vragen. -/
theorem art1_277_altijdMogelijk (a g o : Bool) : art1_277_herstel true true false a g o = true := by cases a <;> cases g <;> cases o <;> rfl

/-- **Wie het gezag terug wil van de andere ouder die het van de rechtbank kreeg, moet laten zien dat er iets is veranderd of dat de rechter verkeerd was ingelicht**, tenzij zij het samen vragen. Hadden zij eerst samen het gezag, dan is er niets opgedragen. Een
ouder die nooit gezag had, kan niet worden "hersteld". -/
theorem art1_277_lid2_grond (b v n : Bool) : art1_277_herstel true true (art1_277_lid2_opgedragen false false true true) true false = false ∧ art1_277_herstel true true true true false true = true ∧
    art1_277_herstel true true true true true = true ∧ art1_277_herstel true true true false false = true ∧ art1_277_lid2_opgedragen true b v n = false ∧ art1_277_herstel true true b v n true false = false := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [art1_277_lid2_opgedragen], rfl⟩

/-- Art. 1:277 lid 2, laatste zin: art. 1:253e is van overeenkomstige toepassing: wie het gezag na het herstel heeft. -/
@[artikel "1:277" 2]
def art1_277_lid2_nieuwGezag (gezamenlijkToegewezen : Bool) (herstelde : Gezagsdrager) : List Gezagsdrager := art1_253e_nieuwGezag gezamenlijkToegewezen herstelde

/-- **Krijgt de moeder het gezag alleen terug, dan verliest de andere ouder het.** -/
theorem art1_277_lid2_verliest (h : Gezagsdrager) : (art1_277_lid2_nieuwGezag false .moeder).contains .andereOuder = false ∧ (art1_277_lid2_nieuwGezag true h).contains .andereOuder = true := ⟨by decide, by cases h <;> decide⟩

/-- Art. 1:278 lid 2: een proeftijd voordat de rechtbank over herstel beslist. -/
@[artikel "1:278" 2]
structure Proeftijd where
  /-- Wie om aanhouding van de beslissing vraagt. -/
  verzoeker : Jeugdpartij := .ouderZonderGezag
  /-- Het gezag van de te herstellen ouder is beëindigd (art. 1:277 lid 1). -/
  gezagWasBeeindigd : Bool := true
  /-- Het verzoek is gedaan "hangende het onderzoek". -/
  onderzoekLoopt : Bool := true
  van : Dag
  tot : Dag
  /-- De eerste dag dat zij door de rechtbank is beëindigd; dat kan "te allen tijde". -/
  beeindigdOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:278 lid 2: "ten hoogste zes maanden". -/
@[artikel "1:278" 2]
def art1_278_proeftijdGeldig (van tot : Dag) : Bool := decide (van ≤ tot) && decide (tot ≤ Kalender.maandenLater van 6)

/-- Art. 1:278 lid 1 en 2: kan de rechtbank de beslissing voor deze proeftijd aanhouden? Dat kunnen de raad en de te herstellen ouder vragen, dezelfden die om herstel kunnen vragen (art. 1:277 lid 1 en 1:278 lid 1). -/
@[artikel "1:278" 1, artikel "1:278" 2]
def Proeftijd.kan (p : Proeftijd) : Bool := Kinderrechtbesluit.herstelGezag.rechtstreeks p.verzoeker && p.gezagWasBeeindigd && p.onderzoekLoopt && art1_278_proeftijdGeldig p.van p.tot

/-- Art. 1:278 lid 2: "gedurende die tijd zal het kind bij de in het gezag te herstellen ouder verblijven", tot de rechtbank de proeftijd beëindigt. -/
@[artikel "1:278" 2]
def Proeftijd.kindBijOuder (p : Proeftijd) (op : Dag) : Bool := p.kan && decide (p.van ≤ op) && decide (op ≤ p.tot) && p.beeindigdOp.all fun d => decide (op < d)

/-- **De proef op de som: het kind woont hoogstens zes maanden bij de ouder die zijn gezag terug wil, en de rechtbank kan daar elke dag een eind aan maken.** De pleegouders kunnen er niet om vragen. Een proeftijd die eindigt voor zij begint, bestaat niet. -/
theorem art1_278_proeftijd :
    let p : Proeftijd := { van := Datum.nr ⟨2024, 2, 9⟩, tot := Datum.nr ⟨2024, 8, 9⟩ }
    p.kindBijOuder (Datum.nr ⟨2024, 8, 9⟩) = true ∧ p.kindBijOuder p.van = true ∧ p.kindBijOuder (p.van - 1) = false ∧ art1_278_proeftijdGeldig p.van p.van = true ∧
      ({ p with tot := Datum.nr ⟨2024, 8, 10⟩ } : Proeftijd).kan = false ∧ ({ p with tot := Datum.nr ⟨2024, 2, 8⟩ } : Proeftijd).kan = false ∧
      ({ p with verzoeker := .raad } : Proeftijd).kan = true ∧ ({ p with verzoeker := .verzorger true } : Proeftijd).kan = false ∧ ({ p with onderzoekLoopt := false } : Proeftijd).kan = false ∧ ({ p with gezagWasBeeindigd := false } : Proeftijd).kan = false ∧
      ({ p with beeindigdOp := some (Datum.nr ⟨2024, 3, 1⟩) } : Proeftijd).kindBijOuder (Datum.nr ⟨2024, 3, 1⟩) = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
