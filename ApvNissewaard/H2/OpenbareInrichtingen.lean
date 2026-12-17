import ApvNissewaard.H2.Lokaal
import ApvNissewaard.H2.Sluitingstijden
import wetgeving.WetboekVanStrafrecht.Boek3.Overtredingen

/-!
# Hoofdstuk 2, afdeling 4 — Toezicht op openbare inrichtingen (2:27–2:33)

Brontekst: `bron/tekst/H2.md`. De sluitingstijden (2:29, 2:30) staan in
`Sluitingstijden.lean`; hier de rest van de afdeling: 2:27, 2:28, 2:28a–2:28i, 2:31, 2:32, 2:33.

Bewezen of vastgelegd:
* 2:28h onder g: de eis "ten minste drie maal verzocht" is overbodig naast "ten minste drie maal
  geweigerd" (`art2_28h_g_verzoeken_overbodig`);
* 2:28b lid 1 b en 2:28f lid 3 toetsen aan dezelfde eisen (2:28d);
* 2:28b lid 2 d verwijst naar een niet-bestaand "vijfde lid" en is geen weigeringsgrond;
* 2:31 b: personeel mag na sluitingstijd blijven, maar niet tijdens een sluiting op grond van
  2:30 (`art2_31_b_personeel_niet_bij_2_30`).
-/

namespace Apv.H2

open Apv

/-! ## APV 2:27 Definities -/

/-- APV 2:27 lid 2: de soorten die "in ieder geval" openbare inrichting zijn. -/
inductive Art2_27_Soort where
  | hotel | restaurant | pension | cafe | waterpijpcafe | cafetaria | snackbar | discotheek
  | buurthuis | clubhuis | afhaalpunt | takeAway | maaltijdbezorging
  /-- Iets anders dan de lijst van lid 2. -/
  | anders
  deriving DecidableEq, Repr

/-- De kenmerken van een ruimte die 2:27 lid 1 a gebruikt. -/
structure Art2_27_Ruimte where
  soort : Art2_27_Soort := .anders
  publiekToegankelijk : Bool := true
  besloten : Bool := true
  /-- Bedrijfsmatig of in een omvang alsof het bedrijfsmatig was. -/
  bedrijfsmatig : Bool := true
  /-- Dranken schenken, rookwaren of spijzen verstrekken of bereiden, of anders dan om niet
  eet- of drinkwaar laten verkrijgen, afhalen of gebruiken. -/
  verstrektEetOfDrinkwaar : Bool := true
  deriving DecidableEq, Repr

/-- APV 2:27 lid 1 a en lid 2: is dit een openbare inrichting? Lid 2 ("in ieder geval")
gaat voor: een soort uit de lijst is altijd een openbare inrichting, ook als lid 1 a niet
past (bijvoorbeeld maaltijdbezorging zonder publiek toegankelijke ruimte). -/
def art2_27_isOpenbareInrichting (r : Art2_27_Ruimte) : Bool :=
  r.soort != .anders ||
  (r.publiekToegankelijk && r.besloten && r.bedrijfsmatig && r.verstrektEetOfDrinkwaar)

/-- Maaltijdbezorging zonder publiek toegankelijke, besloten ruimte is toch een openbare
inrichting (lid 2), hoewel het niet aan lid 1 a voldoet. -/
theorem art2_27_lid2_ruimer_dan_lid1 :
    art2_27_isOpenbareInrichting
      { soort := .maaltijdbezorging, publiekToegankelijk := false, besloten := false } = true := by
  decide

/-- APV 2:27 lid 1 b: een terras (buiten de besloten ruimte, sta- of zitgelegenheid, tegen
vergoeding dranken of spijzen). Lid 2 tweede zin: een terras hoort bij de inrichting. -/
def art2_27_isTerras (buitenBeslotenRuimte zitOfStaGelegenheid tegenVergoeding : Bool) : Bool :=
  buitenBeslotenRuimte && zitOfStaGelegenheid && tegenVergoeding

/-- APV 2:27 lid 3 en 4: de rollen rond een openbare inrichting. -/
inductive Art2_27_Rol where
  /-- Lid 3: voor wiens rekening en risico, plus bestuurders en gevolmachtigden. -/
  | exploitant
  /-- Lid 4: de natuurlijke persoon met de onmiddellijke feitelijke leiding. -/
  | leidinggevende
  deriving DecidableEq, Repr

/-! ## APV 2:28 Exploitatie openbare inrichting -/

/-- APV 2:28 lid 2: plaatsen waar geen vergunning nodig is. -/
inductive Art2_28_Locatie where
  /-- a: in een winkel, als nevenactiviteit van de winkel. -/
  | winkel (nevenactiviteit : Bool)
  | zorginstelling | museum | bedrijfskantine | bedrijfsrestaurant
  | uitvaartcentrum | begraafplaats | crematorium
  | elders
  deriving DecidableEq, Repr

/-- APV 2:28 lid 2: vrijgesteld van de vergunningplicht. -/
def art2_28_lid2_vrijgesteld : Art2_28_Locatie → Bool
  | .winkel n => n
  | .elders => false
  | _ => true

/-- APV 2:28 lid 1 (met lid 2 en 3): exploiteren zonder vergunning. -/
def art2_28_lid1_verboden (r : Art2_27_Ruimte) (l : Art2_28_Locatie)
    (aangewezenCategorie vergunning : Bool) : Prop :=
  overtreding (art2_27_isOpenbareInrichting r = true)
    (vergunning ∨ art2_28_lid2_vrijgesteld l ∨ aangewezenCategorie)

instance (r : Art2_27_Ruimte) (l : Art2_28_Locatie) (a v : Bool) :
    Decidable (art2_28_lid1_verboden r l a v) := by
  unfold art2_28_lid1_verboden; infer_instance

/-- Een café in een winkel dat géén nevenactiviteit is, heeft wel een vergunning nodig. -/
example : art2_28_lid1_verboden { soort := .cafe } (.winkel false) false false := by decide
example : ¬ art2_28_lid1_verboden { soort := .cafe } (.winkel true) false false := by decide

/-- APV 2:28 lid 4: geen positieve fictieve beschikking. -/
def art2_28_lid4_lexSilentioPositivo : Bool := false

/-! ## APV 2:28a Indieningsvereisten -/

/-- APV 2:28a lid 2: de gegevens in de aanvraag. -/
structure Art2_28a_Aanvraag where
  persoonsgegevensEnId : Bool
  /-- b: alleen "indien van toepassing". -/
  verblijfstitelNodig : Bool := false
  verblijfstitel : Bool := false
  bewijsArbeid : Bool
  inrichtingEnActiviteiten : Bool
  adresEnTelefoon : Bool
  kvkNummer : Bool
  beschikkingsrecht : Bool
  /-- h: voor iedere exploitant en leidinggevende de datum van de VOG, of geen VOG. -/
  vogDatums : List (Option Datum)
  aanvraagDatum : Datum
  deriving DecidableEq, Repr

/-- Maanden sinds het jaar 0 (voor "binnen drie maanden"). -/
def Datum.maandIndex (d : Datum) : Nat := d.jaar * 12 + d.maand

/-- APV 2:28a lid 2 h: de VOG is "opgesteld binnen drie maanden voorafgaand aan de aanvraag".
We tellen kalendermaanden: de VOG van 15 maart is bruikbaar tot en met 15 juni. -/
def art2_28a_lid2h_vogRecent (vog aanvraag : Datum) : Bool :=
  let v := (vog.maandIndex, vog.dag)
  let a := (aanvraag.maandIndex, aanvraag.dag)
  -- vog ≤ aanvraag ≤ vog + 3 maanden (lexicografisch op (maand, dag))
  (v.1 < a.1 || (v.1 == a.1 && v.2 ≤ a.2)) &&
  (a.1 < v.1 + 3 || (a.1 == v.1 + 3 && a.2 ≤ v.2))

/-- APV 2:28a lid 2: de aanvraag is volledig. -/
def art2_28a_lid2_volledig (a : Art2_28a_Aanvraag) : Bool :=
  a.persoonsgegevensEnId && (!a.verblijfstitelNodig || a.verblijfstitel) && a.bewijsArbeid &&
  a.inrichtingEnActiviteiten && a.adresEnTelefoon && a.kvkNummer && a.beschikkingsrecht &&
  !a.vogDatums.isEmpty &&
  a.vogDatums.all (fun d => d.any (fun datum => art2_28a_lid2h_vogRecent datum a.aanvraagDatum))

/-- APV 2:28a leden 1–3: aanvraag door exploitant op het vastgestelde formulier,
met alle toepasselijke gegevens en eventueel gevraagde aanvullingen. -/
def art2_28a_nageleefd (a : Art2_28a_Aanvraag) (exploitant vastgesteldFormulier
    aanvullendeGegevensVerlangd aanvullendeGegevens : Prop) : Prop :=
  exploitant ∧ vastgesteldFormulier ∧ art2_28a_lid2_volledig a ∧
    (aanvullendeGegevensVerlangd → aanvullendeGegevens)

example : art2_28a_lid2h_vogRecent ⟨2024, 3, 15⟩ ⟨2024, 6, 15⟩ = true := by decide
example : art2_28a_lid2h_vogRecent ⟨2024, 3, 15⟩ ⟨2024, 6, 16⟩ = false := by decide
example : art2_28a_lid2h_vogRecent ⟨2024, 11, 20⟩ ⟨2025, 1, 5⟩ = true := by decide

/-! ## APV 2:28d Eisen aan exploitant en leidinggevenden -/

/-- Een persoon (exploitant of leidinggevende) met de kenmerken die 2:28d toetst. -/
structure Art2_28d_Persoon where
  leeftijd : Nat
  slechtLevensgedrag : Bool := false
  onderCuratele : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:28d: de persoon voldoet aan de eisen (18+, geen slecht levensgedrag, geen
curatele). -/
def art2_28d_voldoet (p : Art2_28d_Persoon) : Bool :=
  18 ≤ p.leeftijd && !p.slechtLevensgedrag && !p.onderCuratele

example : art2_28d_voldoet { leeftijd := 18 } = true := by decide
example : art2_28d_voldoet { leeftijd := 17 } = false := by decide

/-! ## APV 2:28b Weigeringsgronden -/

/-- APV 2:28b lid 1: de burgemeester **moet** weigeren. -/
def art2_28b_lid1_moetWeigeren (strijdOmgevingsplan : Bool) (personen : List Art2_28d_Persoon) :
    Bool :=
  strijdOmgevingsplan || personen.any (fun p => !art2_28d_voldoet p)

/-- APV 2:28b lid 2: de facultatieve weigeringsgronden. Onderdeel d is **geen** grond maar een
afwegingsvoorschrift ("houdt de burgemeester rekening met"), en het verwijst naar "de in het
vijfde lid onder a genoemde weigeringsgrond"; 2:28b heeft maar twee leden. Bedoeld is lid 2
onder a. Daarom is d hier geen constructor maar een parameter bij `openbareOrde`. -/
inductive Art2_28b_Lid2_Grond where
  /-- a (met d als afwegingskader: karakter van straat en wijk, aard van de inrichting,
  spanning op het woonmilieu). -/
  | openbareOrdeOfWoonklimaat
  /-- b: feitelijke toestand zal niet overeenkomen met de aanvraag. -/
  | feitelijkeToestand
  /-- c: aanwijzingen voor illegale arbeid (Wav, Vw 2000). -/
  | illegaleArbeid
  /-- e: binnen drie jaar een inrichting geëxploiteerd die gesloten is geweest. -/
  | eerdereSluiting
  deriving DecidableEq, Repr

/-- APV 2:28b lid 2 e: "binnen drie jaar voor de aanvraag". Dagen; drie jaar = 3 × 365
(schrikkeldagen genegeerd; zie TODO). -/
def art2_28b_lid2e_binnenDrieJaar (sluiting aanvraag : Dag) : Bool :=
  sluiting ≤ aanvraag && aanvraag ≤ sluiting + 3 * 365
-- TODO: een echte kalender voor "drie jaar" (schrikkeljaren).

/-- APV 2:28b lid 2: aanvullende facultatieve weigeringsgronden, naast 1:8. -/
def art2_28b_lid2_kanWeigeren (gevaarOrdeOfWoonLeefklimaat verwachteAfwijkingAanvraag
    aanwijzingenStrijdWavOfVw eerdereExploitatieGeslotenBinnenTermijn : Prop) : Prop :=
  gevaarOrdeOfWoonLeefklimaat ∨ verwachteAfwijkingAanvraag ∨ aanwijzingenStrijdWavOfVw ∨
    eerdereExploitatieGeslotenBinnenTermijn

/-! ## APV 2:28c Inhoud exploitatievergunning -/

/-- APV 2:28c lid 1 en 2: wat in de vergunning en het aanhangsel staat. -/
structure Art2_28c_Vergunning where
  vergunninghouder : String
  bedrijfsuitoefening : String
  plaats : String
  /-- d: situering en oppervlakte van terrassen (m²). -/
  terrassen : List (String × Nat) := []
  voorschriften : List String := []
  /-- Lid 2: het aanhangsel met de leidinggevenden. -/
  aanhangsel : List String := []
  deriving DecidableEq, Repr

/-- APV 2:28c lid 3: vergunning en aanhangsel (of afschriften) zijn in de inrichting aanwezig. -/
def art2_28c_lid3_nageleefd (vergunningAanwezig aanhangselAanwezig : Bool) : Bool :=
  vergunningAanwezig && aanhangselAanwezig

/-! ## APV 2:28e / 2:28f Aanwezigheid en bijschrijving leidinggevende -/

/-- De status van een verzoek om bijschrijving (2:28f). -/
structure Art2_28f_Verzoek where
  /-- Lid 2: de ontvangst is bevestigd. -/
  ontvangstBevestigd : Bool
  /-- Er is al op het verzoek beslist. -/
  beslist : Bool
  deriving DecidableEq, Repr

/-- APV 2:28f leden 1–2: melding door exploitant en onverwijlde schriftelijke of
elektronische ontvangstbevestiging door de burgemeester. -/
def art2_28f_lid2_nageleefd (exploitantHeeftGemeld onverwijld schriftelijk elektronisch : Prop) : Prop :=
  exploitantHeeftGemeld → onverwijld ∧ (schriftelijk ∨ elektronisch)

/-- APV 2:28e: geopend voor publiek zonder dat (a) een vermelde exploitant/leidinggevende
aanwezig is, of (b) een persoon wiens bijschrijving bevestigd is gevraagd en nog niet beslist. -/
def art2_28e_verboden (geopend vermeldePersoonAanwezig : Bool)
    (aanwezigeAanvragers : List Art2_28f_Verzoek) : Prop :=
  overtreding geopend
    (vermeldePersoonAanwezig ∨ aanwezigeAanvragers.any (fun v => v.ontvangstBevestigd && !v.beslist))

instance (g v : Bool) (l : List Art2_28f_Verzoek) : Decidable (art2_28e_verboden g v l) := by
  unfold art2_28e_verboden; infer_instance

/-- Na een (afwijzende of toewijzende) beslissing telt de aanvrager niet meer onder b. -/
example : art2_28e_verboden true false [⟨true, true⟩] := by decide
example : ¬ art2_28e_verboden true false [⟨true, false⟩] := by decide

/-- APV 2:28f lid 3: de burgemeester weigert de bijschrijving als de persoon niet aan 2:28d
voldoet (en, gelezen als "alleen dan", verleent haar anders). -/
def art2_28f_lid3_weigeren (p : Art2_28d_Persoon) : Bool := !art2_28d_voldoet p

/-- 2:28b lid 1 b en 2:28f lid 3 zijn consistent: een persoon die bij bijschrijving geweigerd
moet worden, zou bij de vergunningaanvraag ook tot een verplichte weigering hebben geleid. -/
theorem art2_28f_consistent_met_2_28b (p : Art2_28d_Persoon) (opl : Bool) :
    art2_28f_lid3_weigeren p = true → art2_28b_lid1_moetWeigeren opl [p] = true := by
  simp [art2_28f_lid3_weigeren, art2_28b_lid1_moetWeigeren]
  intro h; exact Or.inr h

/-! ## APV 2:28g Wijziging exploitatievergunning -/

/-- APV 2:28g lid 1: een wijziging moet "binnen één maand" gemeld worden. Dagen; één maand
benaderd als 31 dagen (ruimste lezing). -/
def art2_28g_lid1_tijdigGemeld (wijziging melding : Dag) : Bool :=
  wijziging ≤ melding && melding ≤ wijziging + 31

/-- APV 2:28g lid 1: een afwijking van de vergunde omschrijving moet worden gemeld. -/
def art2_28g_lid1_nageleefd (afwijkingVanVergundeOmschrijving : Prop)
    (wijziging : Dag) (meldingAanBurgemeester : Option Dag) : Prop :=
  afwijkingVanVergundeOmschrijving →
    ∃ dag, meldingAanBurgemeester = some dag ∧ art2_28g_lid1_tijdigGemeld wijziging dag

/-- APV 2:28g lid 2: als de inrichting voldoet, wordt de gewijzigde vergunning verstrekt. -/
def art2_28g_lid2_moetVerstrekken (wijzigingBetreftVergunning voldoetAanEisen : Prop) : Prop :=
  wijzigingBetreftVergunning ∧ voldoetAanEisen

/-! ## APV 2:28h Intrekkings-, wijzigings- en schorsingsgronden -/

/-- Een verzoek om bijschrijving (2:28f lid 1) en of het geweigerd is (2:28f lid 3). -/
structure Art2_28h_Verzoek where
  dag : Dag
  geweigerd : Bool
  deriving DecidableEq, Repr

/-- Verzoeken in de periode van twee jaar (730 dagen) tot en met dag `t`. -/
def art2_28h_inPeriode (t : Dag) (v : Art2_28h_Verzoek) : Bool :=
  v.dag ≤ t && t < v.dag + 730

/-- APV 2:28h onder g: in een periode van twee jaar ten minste drie verzoeken **en** ten
minste drie weigeringen. -/
def art2_28h_g (vs : List Art2_28h_Verzoek) (t : Dag) : Bool :=
  3 ≤ (vs.filter (art2_28h_inPeriode t)).length &&
  3 ≤ ((vs.filter (art2_28h_inPeriode t)).filter (·.geweigerd)).length

/-- **2:28h onder g, eerste helft is overbodig**: drie weigeringen in de periode zijn ook
drie verzoeken in de periode. De voorwaarde is dus gewoon "ten minste drie weigeringen". -/
theorem art2_28h_g_verzoeken_overbodig (vs : List Art2_28h_Verzoek) (t : Dag) :
    art2_28h_g vs t = decide (3 ≤ ((vs.filter (art2_28h_inPeriode t)).filter (·.geweigerd)).length) := by
  unfold art2_28h_g
  have h := List.length_filter_le (·.geweigerd) (vs.filter (art2_28h_inPeriode t))
  by_cases h3 : 3 ≤ ((vs.filter (art2_28h_inPeriode t)).filter (·.geweigerd)).length
  · have : 3 ≤ (vs.filter (art2_28h_inPeriode t)).length := Nat.le_trans h3 h
    rw [decide_eq_true this]
    rfl
  · rw [decide_eq_false h3]
    cases decide (3 ≤ (vs.filter (art2_28h_inPeriode t)).length) <;> rfl

/-- De gronden van 2:28h (facultatief: "kan … intrekken, wijzigen of schorsen"). -/
inductive Art2_28h_Grond where
  | overtredingAfdeling | eisenNietMeer | gevaarActiviteiten | strafbareFeiten
  | discriminatie | vreesGevaar | herhaaldWeigeringBijschrijving
  deriving DecidableEq, Repr

/-- Onder b koppelt aan 2:28d. -/
def art2_28h_b (personen : List Art2_28d_Persoon) : Bool :=
  personen.any (fun p => !art2_28d_voldoet p)

/-- APV 2:28h: facultatieve gronden a–g. De herhaalde weigeringen komen uit één dossier. -/
def art2_28h_kanIngrijpen (personen : List Art2_28d_Persoon)
    (verzoeken : List Art2_28h_Verzoek) (dag : Dag)
    (overtredingAfdeling gevaarActiviteiten strafbareFeiten discriminatie vreesGevaar : Prop) : Prop :=
  overtredingAfdeling ∨ art2_28h_b personen ∨ gevaarActiviteiten ∨ strafbareFeiten ∨
    discriminatie ∨ vreesGevaar ∨ art2_28h_g verzoeken dag

/-! ## APV 2:28i Beëindiging en overgang exploitatie -/

/-- APV 2:28i lid 1: melding van beëindiging "binnen twee weken". -/
def art2_28i_lid1_tijdig (beeindiging melding : Dag) : Bool :=
  beeindiging ≤ melding && melding ≤ beeindiging + weken 2

/-- APV 2:28i lid 2: de toestemming tot voortzetting geldt totdat op de aanvraag is beslist. -/
def art2_28i_lid2_toestemmingGeldt (toestemming : Bool) (beslisdag : Option Dag) (t : Dag) : Bool :=
  toestemming && match beslisdag with
    | none => true
    | some b => t < b

/-- APV 2:28i lid 2: voortzetting na aanvraag bij ongewijzigde overname. -/
def art2_28i_lid2_kanToestaan (ongewijzigdeOvername verzoekRechtsopvolger aanvraagIngediend : Prop) :
    Prop :=
  ongewijzigdeOvername ∧ verzoekRechtsopvolger ∧ aanvraagIngediend

/-! ## APV 2:31 Verboden gedragingen -/

/-- De gedragingen van 2:31. -/
inductive Art2_31_Gedraging where
  /-- a: de orde verstoren. -/
  | ordeVerstoren
  /-- b: zich in de inrichting bevinden. -/
  | aanwezig
  /-- c: op het terras verstrekken aan wie het terras niet gebruikt. -/
  | terrasVerstrekkingAanNietGebruikers
  /-- d: dienst doen in kennelijke staat van dronkenschap of onder invloed. -/
  | dienstOnderInvloed
  deriving DecidableEq, Repr

/-- APV 2:31 onder b: zich in de inrichting bevinden (1) na sluitingstijd, tenzij personeel,
of (2) tijdens een sluiting krachtens 2:30 lid 1. Grammaticaal hoort "tenzij het personeel
betreft" alleen bij (1). -/
def art2_31_b_verboden (b : Option Art2_30_Besluit) (personeel : Bool) (t : Moment) : Prop :=
  (art2_30_gesloten b false t ∧ personeel = false) ∨
  (b.isSome ∧ art2_30_gesloten b false t)

/-- **Gevolg van de letterlijke tekst:** personeel dat aanwezig is tijdens een sluiting op
grond van 2:30 overtreedt 2:31 b; na de gewone sluitingstijd (2:29) niet. -/
theorem art2_31_b_personeel_niet_bij_2_30 (t : Moment) :
    art2_31_b_verboden (some .sluiting) true t ∧
    ¬ art2_31_b_verboden none true ⟨.vrijdag, hm 3 0, by decide⟩ := by
  refine ⟨Or.inr ⟨rfl, by simp [art2_30_gesloten]⟩, ?_⟩
  simp [art2_31_b_verboden]

/-- Bezoekers (geen personeel) mogen na sluitingstijd (2:29 lid 1) niet in de inrichting zijn. -/
theorem art2_31_b_bezoeker_na_sluitingstijd (t : Moment)
    (h : art2_29_lid1_inrichtingGesloten t) : art2_31_b_verboden none false t :=
  Or.inl ⟨(art2_30_zonder_besluit false t).mpr h, rfl⟩

/-- APV 2:31 onderdelen a–d, inclusief het specifieke aanwezigheidsverbod. -/
def art2_31_verboden (openbareInrichting ordeVerstoord aanwezig terrasVerstrektAanNietGebruiker
    dienstKennelijkOnderInvloed : Prop) (b : Option Art2_30_Besluit) (personeel : Bool)
    (t : Moment) : Prop :=
  openbareInrichting ∧ (ordeVerstoord ∨ (aanwezig ∧ art2_31_b_verboden b personeel t) ∨
    terrasVerstrektAanNietGebruiker ∨ dienstKennelijkOnderInvloed)

/-! ## APV 2:32 Handel binnen openbare inrichtingen -/

/-- APV 2:32: de exploitant laat toe dat een handelaar (art. 437 lid 1 Sr; zie 2:66), of een
voor hem handelend persoon (art. 437 lid 2 Sr), in de inrichting goederen verwerft, verkoopt
of overdraagt. `dader` is wie de transactie verricht; `handelaar` is de handelaar voor wie hij
eventueel optreedt. -/
def art2_32_overtreding {P : Type} (amvb : Wetgeving.WetboekVanStrafrecht.Art437_Aanwijzing P)
    (dader handelaar : P) (treedtOpVoorHandelaar transactieInInrichting exploitantStaatToe : Prop) :
    Prop :=
  (Wetgeving.WetboekVanStrafrecht.art437_lid1_handelaar amvb dader ∨
      Wetgeving.WetboekVanStrafrecht.art437_lid2_optredendVoor amvb handelaar
        treedtOpVoorHandelaar) ∧
    transactieInInrichting ∧ exploitantStaatToe

/-- Een persoon die niet bij de AMvB is aangewezen en voor niemand optreedt, valt buiten 2:32. -/
theorem art2_32_alleenAangewezen {P : Type}
    (amvb : Wetgeving.WetboekVanStrafrecht.Art437_Aanwijzing P) (d h : P) (t e : Prop)
    (hd : ¬ amvb.aangewezen d) : ¬ art2_32_overtreding amvb d h False t e := by
  simp [art2_32_overtreding, Wetgeving.WetboekVanStrafrecht.art437_lid1_handelaar,
    Wetgeving.WetboekVanStrafrecht.art437_lid2_optredendVoor, hd]

/-! ## APV 2:33 Het college als bevoegd bestuursorgaan -/

/-- De artikelen die 2:33 noemt: "artikel 2:28 tot en met 2:30". We lezen dat inclusief
2:28a–2:28i (die tussen 2:28 en 2:29 staan). -/
inductive Art2_33_Artikel where
  | a2_28 | a2_28a | a2_28b | a2_28c | a2_28d | a2_28e | a2_28f | a2_28g | a2_28h | a2_28i
  | a2_29 | a2_30
  /-- Elk ander artikel. -/
  | ander
  deriving DecidableEq, Repr

/-- APV 2:33: wie is bevoegd? Het college als de inrichting geen publiek gebouw of erf in de
zin van art. 174 Gemeentewet is (en het artikel in de reeks 2:28–2:30 valt), anders de
burgemeester (zoals in die artikelen zelf staat). -/
def art2_33_bevoegd (o : Wetgeving.Gemeentewet.Art174_Object) (a : Art2_33_Artikel) :
    Bestuursorgaan :=
  if !Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o && a != .ander then .college
  else .burgemeester

/-- Voor een publiek gebouw of erf blijft de burgemeester bevoegd, in lijn met art. 174 lid 3
Gemeentewet. -/
theorem art2_33_volgt_art174 (o : Wetgeving.Gemeentewet.Art174_Object) (a : Art2_33_Artikel)
    (h : Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o = true) :
    (Wetgeving.Gemeentewet.art174_lid3_uitvoerder o).map Bestuursorgaan.vanGemeentewet =
      some (art2_33_bevoegd o a) := by
  simp [Wetgeving.Gemeentewet.art174_lid3_publiekGebouwOfErf o h, art2_33_bevoegd, h,
    Bestuursorgaan.vanGemeentewet]

/-- Voor een inrichting die geen publiek gebouw is (bijvoorbeeld alleen een terras of een
maaltijdbezorger zonder publieksruimte), verleent het college de exploitatievergunning,
hoewel 2:28 lid 1 "vergunning van de burgemeester" zegt. -/
example : art2_33_bevoegd {} .a2_28 = .college := by decide
example : art2_33_bevoegd { voorPubliekOpenstaandGebouw := true } .a2_28 = .burgemeester := by
  decide

end Apv.H2
