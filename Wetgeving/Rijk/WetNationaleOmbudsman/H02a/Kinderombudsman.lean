import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid
import Wetgeving.Rijk.WetNationaleOmbudsman.H03.Onderzoek

/-!
# Wet Nationale ombudsman, hoofdstuk IIa: de Kinderombudsman (art. 11a–11e)

Bron: BWBR0003372, toestand 2022-07-01.
<https://wetten.overheid.nl/BWBR0003372/2022-07-01>
-/

namespace Wetgeving.WetNationaleOmbudsman

/-- Art. 11a onder a: een jeugdige heeft "de meerderjarigheidsleeftijd" nog niet bereikt. Dat is de leeftijd van art. 1:233 BW; wie eerder meerderjarig is verklaard, heeft die leeftijd nog niet. -/
@[artikel "11a"]
def jeugdige (geboren op : Datum) : Bool := BurgerlijkWetboek.art1_233_minderjarig geboren op

/-- **Een moeder van zestien die meerderjarig is verklaard, blijft een jeugdige voor de Kinderombudsman.** Voor het Burgerlijk Wetboek is zij het niet meer. -/
theorem jeugdige_ookNaMeerderjarigverklaring (g o : Datum) (h : BurgerlijkWetboek.art1_233_minderjarig g o = true) :
    jeugdige g o = true ∧ BurgerlijkWetboek.art1_233_minderjarig g o true = false ∧ (jeugdige g o = false ↔ g.leeftijdBereikt o 18 = true) := by
  refine ⟨h, by simp [BurgerlijkWetboek.art1_233_minderjarig], by simp [jeugdige, BurgerlijkWetboek.art1_233_minderjarig]⟩

/-! ## Taak (art. 11b) -/

/-- Wat de Kinderombudsman in elk geval doet (art. 11b lid 2). -/
@[artikel "11b" 1, artikel "11b" 2]
inductive Kindertaak where
  /-- a -/
  | voorlichting
  /-- b: advies aan regering of Kamers over wetgeving en beleid. -/
  | advies (gevraagd : Bool)
  /-- c: onderzoek naar aanleiding van klachten of uit eigen beweging. -/
  | onderzoek (naKlacht : Bool)
  /-- d: toezicht op klachtbehandeling door een andere instantie. `ombudsman`: die instantie is zelf een ombudsman. -/
  | toezichtOpKlachten (ombudsman : Bool)
  deriving DecidableEq, Repr

/-- Art. 11b lid 2: hoort dit bij de taak? Alleen toezicht op een ombudsman niet. Interpretatiekeuze: "de ombudsman" in onderdeel d is volgens art. 1 de Nationale ombudsman. -/
@[artikel "11b" 1, artikel "11b" 2]
def Kindertaak.hoortErbij : Kindertaak → Bool
  | .toezichtOpKlachten ombudsman => !ombudsman
  | _ => true

/-- **Niemand hoeft het de Kinderombudsman te vragen**: advies en onderzoek kan hij uit zichzelf doen. Alleen op zijn eigen chef houdt hij geen toezicht. -/
theorem kindertaak_uitZichzelf (t : Kindertaak) : (t.hoortErbij = false ↔ t = .toezichtOpKlachten true) ∧ (Kindertaak.advies false).hoortErbij = true ∧ (Kindertaak.onderzoek false).hoortErbij = true := by
  rcases t with _ | _ | _ | (_ | _) <;> simp [Kindertaak.hoortErbij]

/-- Art. 11b lid 3: waarmee de Kinderombudsman zo veel mogelijk rekening houdt. -/
@[artikel "11b" 3]
def rekeningGehouden (meningJeugdigen belangen belevingswereld : Bool) : Bool := meningJeugdigen && belangen && belevingswereld

vereist IVRK art "12" voor rekeningGehouden omdat "art. 11b lid 3: het recht van het kind om te worden gehoord"

/-- Voor een kind kiezen zonder te vragen wat het zelf vindt, is niet genoeg. -/
theorem rekeningGehouden_mening (b l : Bool) : rekeningGehouden false b l = false ∧ rekeningGehouden true b l = (b && l) := by cases b <;> cases l <;> decide

/-! ## Klagen (art. 11c) -/

/-- Het terrein waarop een organisatie een taak ten aanzien van jeugdigen heeft (art. 11c lid 1 onder b, 2°). -/
@[artikel "11c" 1]
inductive Terrein where
  | onderwijs | jeugdhulp | kinderopvang | gezondheidszorg
  /-- Bijvoorbeeld sport of een winkel. -/
  | ander
  deriving DecidableEq, Repr

/-- Over wie de klacht gaat (art. 11c lid 1). -/
@[artikel "11c" 1, artikel "11c" 3]
inductive BeklaagdeJeugd where
  /-- a -/
  | bestuursorgaan (g : Gedraging)
  /-- b: een orgaan van een rechtspersoon of een medewerker ervan. Bij een medewerker geeft
  het laatste argument aan of hij in de uitoefening van zijn functie handelde (lid 3). -/
  | rechtspersoon (wettelijkeTaak : Bool) (terrein : Terrein) (inFunctieAlsMedewerker : Bool := true)
  deriving DecidableEq, Repr

/-- Art. 11c lid 1: kan een ieder hierover klagen bij de Kinderombudsman? Bij een bestuursorgaan telt een eigen voorziening van de gemeente niet mee. -/
@[artikel "11c" 1]
def BeklaagdeJeugd.klachtMogelijk : BeklaagdeJeugd → Bool
  | .bestuursorgaan g => { g with instantie := .nationaal }.onderDeWet
  | .rechtspersoon wettelijkeTaak terrein inFunctie => inFunctie && (wettelijkeTaak || terrein != .ander)

/-- **Over een gemeente met een eigen ombudsman kan een kind toch naar de Kinderombudsman**, ook waar de Nationale ombudsman zelf niet bevoegd is. -/
theorem kinderombudsman_ookEigenVoorziening (d : Decentraal) : let g : Gedraging := { orgaan := .decentraal d, instantie := .decentraal }
    g.onderDeWet = false ∧ (BeklaagdeJeugd.bestuursorgaan g).klachtMogelijk = true := by
  simp [Gedraging.onderDeWet, Gedraging.onderdelen, BeklaagdeJeugd.klachtMogelijk, Orgaan.isDecentraal]

/-- **Over een school of ziekenhuis kan een kind klagen, over een sportclub niet**, tenzij die een wettelijke taak voor jeugdigen heeft. -/
theorem kinderombudsman_sportclub (t : Terrein) : ((BeklaagdeJeugd.rechtspersoon false t).klachtMogelijk = false ↔ t = .ander) ∧ (BeklaagdeJeugd.rechtspersoon true t).klachtMogelijk = true := by
  cases t <;> decide

/-! ## Gedraging van een medewerker (art. 11c lid 3) -/

/-- Een gedraging van een zorgmedewerker wordt aan de instelling toegerekend als zij in de
uitoefening van de functie plaatsvond. Een gedraging in privétijd geeft die grondslag niet. -/
theorem art11c_lid3_zorgmedewerker :
    (BeklaagdeJeugd.rechtspersoon false .gezondheidszorg true).klachtMogelijk = true ∧
    (BeklaagdeJeugd.rechtspersoon false .gezondheidszorg false).klachtMogelijk = false := by decide

/-! ## Onderzoek (art. 11d) -/

/-- Een klacht bij de Kinderombudsman (art. 11c en 11d). -/
@[artikel "11c" 2, artikel "11d" 2]
structure Kinderklacht where
  over : BeklaagdeJeugd
  /-- Art. 11d lid 2: mondeling mag. -/
  mondeling : Bool := false
  feiten : Awb.Onbevoegdheidsfeiten := {}
  gronden : List Awb.GeenPlicht := []
  termijn : Awb.Verzoektermijn
  ingediend : Dag
  deriving DecidableEq, Repr

/-- Art. 11d lid 2: bij een mondelinge klacht gelden art. 9:23 onder a en 9:28 Awb niet: vormgebreken tellen niet. -/
@[artikel "11d" 2]
def Kinderklacht.geldendeGronden (k : Kinderklacht) : List Awb.GeenPlicht := if k.mondeling then k.gronden.filter (· != .verzoekschriftVoldoetNiet) else k.gronden

/-- Art. 11c lid 2 en 11d lid 1–3: wat moet de Kinderombudsman met de klacht? Titel 9.2 Awb geldt. Over een privaatrechtelijke organisatie mag hij onderzoek doen, maar hoeft het niet. -/
@[artikel "11c" 2, artikel "11d" 1, artikel "11d" 2, artikel "11d" 3]
def Kinderklacht.onderzoeksplicht (k : Kinderklacht) : Awb.Onderzoeksplicht :=
  if !k.over.klachtMogelijk then .onbevoegd else
    match k.over, Awb.onderzoeksplicht k.feiten k.geldendeGronden k.termijn k.ingediend with
    | .rechtspersoon _ _ _, .verplicht => .vrij
    | _, p => p

/-- **Een klacht over een school of jeugdhulpinstelling hoeft de Kinderombudsman nooit te onderzoeken.** -/
theorem kinderombudsman_schoolNietVerplicht (k : Kinderklacht) (w : Bool) (t : Terrein) (h : k.over = .rechtspersoon w t) : k.onderzoeksplicht ≠ .verplicht := by
  unfold Kinderklacht.onderzoeksplicht
  rw [h]
  split
  · decide
  · cases Awb.onderzoeksplicht k.feiten k.geldendeGronden k.termijn k.ingediend <;> simp

/-- **Een kind mag bellen.** Een mondelinge klacht zonder handtekening, adres of datum moet worden onderzocht; dezelfde klacht op papier hoeft niet. -/
theorem kinderombudsman_mondeling (g : Gedraging) (hg : (BeklaagdeJeugd.bestuursorgaan g).klachtMogelijk = true) (t : Awb.Verzoektermijn) (d : Dag) (ht : t.teLaat d = false) :
    let k (m : Bool) : Kinderklacht := { over := .bestuursorgaan g, mondeling := m, gronden := [.verzoekschriftVoldoetNiet], termijn := t, ingediend := d }
    (k true).onderzoeksplicht = .verplicht ∧ (k false).onderzoeksplicht = .vrij := by
  have hb : ({} : Awb.Onbevoegdheidsfeiten).bevoegd = true := by decide
  constructor <;> simp [Kinderklacht.onderzoeksplicht, Kinderklacht.geldendeGronden, hg, Awb.onderzoeksplicht, hb, ht, Awb.GeenPlicht.geldt]

/-- Art. 11d lid 4 en 11i lid 2, met art. 9:33 Awb: wie de vergoeding aan getuigen en anderen betaalt als het over een privaatrechtelijke organisatie gaat: het Rijk, behalve aan wie als ambtenaar werd
opgeroepen. -/
@[artikel "11d" 4, artikel "11i" 2]
def vergoedingBijRechtspersoon (opgeroepenAlsAmbtenaar : Bool) : Awb.OmbudsVergoeding := if opgeroepenAlsAmbtenaar then .geen else .rijk

/-- **De school betaalt de getuigen niet.** Art. 11d lid 4 bevestigt wat art. 9:33 Awb al zegt: alleen een decentrale overheid betaalt zelf. -/
theorem vergoeding_bevestigtAwb (a : Bool) : vergoedingBijRechtspersoon a = Awb.art9_33_vergoeding false a ∧ Awb.art9_33_vergoeding true false = .decentraleRechtspersoon := by cases a <;> decide

/-! ## Verslag (art. 11e) -/

/-- Art. 11e lid 1: wie het jaarverslag van de Kinderombudsman krijgt. `wenselijk`: aan anderen "voor zover hij dat wenselijk acht". -/
@[artikel "11e" 1]
def jaarverslagKinderombudsmanAan (wenselijk : Bool) : Ontvanger → Bool
  | .statenGeneraal | .ministers => true
  | .bestuurVan _ | .anderen => wenselijk

/-- Art. 11e lid 3: wie de Kinderombudsman dadelijk na een onderzoek kan inlichten: de Kamers en de vertegenwoordigende organen van provincies en gemeenten. -/
@[artikel "11e" 3]
def dadelijkInlichtenKinderombudsman (vanBelang opVerzoek : Bool) : Ontvanger → Bool
  | .statenGeneraal | .bestuurVan .provincie | .bestuurVan .gemeente => vanBelang || opVerzoek
  | _ => false

/-- **De eilandsraad van Bonaire is bij de Kinderombudsman vergeten.** De Nationale ombudsman kan een eilandsraad en een samenwerkingsverband (denk aan de jeugdhulpregio) dadelijk inlichten, de Kinderombudsman
naar de letter alleen provinciale staten en gemeenteraden. -/
theorem inlichten_eilandsraadVergeten (d : Decentraal) : (dadelijkInlichtenKinderombudsman true true (.bestuurVan d) = false ↔ d ≠ .provincie ∧ d ≠ .gemeente) ∧
    dadelijkInlichten true false (.bestuurVan d) = true ∧ dadelijkInlichten false false (.bestuurVan d) = false ∧ dadelijkInlichten true true .ministers = false ∧
      jaarverslagKinderombudsmanAan false (.bestuurVan d) = false ∧ jaarverslagKinderombudsmanAan true .anderen = true ∧ jaarverslagAan [d] .anderen = false := by
  cases d <;> simp [dadelijkInlichtenKinderombudsman, dadelijkInlichten, jaarverslagKinderombudsmanAan, jaarverslagAan]

end Wetgeving.WetNationaleOmbudsman
