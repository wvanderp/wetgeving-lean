import Wetgeving.Rijk.Politiewet2012.H07.Klachten
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H02.Organisatie
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Verstrekking

/-!
# Wiv 2017, hoofdstuk 6: samenwerking (art. 86–96)

Bron: zie `H01/Begrippen.lean`. De weging van een buitenlandse dienst (art. 88) en het verstrekken van gegevens (art. 89 lid
1–3) staan in `H03/Verstrekking.lean`.

Interpretatiekeuze: art. 90 lid 3 verklaart voor een verzoek aan een buitenlandse dienst "hetgeen bij of krachtens deze
paragrafen" is bepaald van toepassing, en noemt § 3.2.5, 4.2 en 4.3. De toetsingscommissie staat in § 3.2.2. We lezen dat zij
toch toetst, omdat het om dezelfde toestemming gaat; `art90_lid3_toetsLetterlijk` geeft de andere lezing.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Tussen de twee diensten (art. 86 en 87) -/

/-- Een verzoek van de ene dienst aan de andere om ondersteuning. -/
@[artikel "86" 2, artikel "86" 3, artikel "86" 5]
structure Ondersteuningsverzoek where
  door : Dienst
  /-- Wie het verzoek ondertekent. -/
  verzoeker : Verlener
  /-- Het gaat om een bevoegdheid van § 3.2.5, 4.2 of 4.3. -/
  bijzondereBevoegdheid : Bool
  nauwkeurigOmschreven : Bool
  /-- Lid 5: alleen het uitlenen van technische apparatuur. -/
  alleenApparatuur : Bool := false
  /-- Lid 4: de ministers regelden dit voor een gezamenlijk werkverband. -/
  regelingWerkverband : Bool := false
  toestemming : Option (Dienst × Verlener)
  deriving DecidableEq, Repr

/-- Art. 86 lid 3 en 5: wie het verzoek kan doen. Voor apparatuur kan het ook namens het hoofd. -/
@[artikel "86" 3, artikel "86" 5]
def Ondersteuningsverzoek.verzoekInOrde (o : Ondersteuningsverzoek) : Bool :=
  !o.bijzondereBevoegdheid || o.regelingWerkverband ||
    (o.nauwkeurigOmschreven &&
      ([Verlener.minister, .hoofd].contains o.verzoeker || (o.alleenApparatuur && o.verzoeker == .aangewezenAmbtenaar)))

/-- Art. 86 lid 2–5: mag de andere dienst helpen? Zijn eigen minister of hoofd moet toestemming geven; die eis blijft ook bij
een gezamenlijk werkverband (lid 4 zet alleen de eerste volzin van lid 3 opzij). -/
@[artikel "86" 1, artikel "86" 2, artikel "86" 3, artikel "86" 4, artikel "86" 5]
def Ondersteuningsverzoek.verlenen (o : Ondersteuningsverzoek) : Bool :=
  o.verzoekInOrde &&
    (!o.bijzondereBevoegdheid || o.toestemming == some (o.door.andere, .minister) ||
      o.toestemming == some (o.door.andere, .hoofd))

/-- Art. 86 lid 3: verantwoordelijk voor de uitvoering is de minister die om hulp vroeg. -/
@[artikel "86" 3]
def Ondersteuningsverzoek.verantwoordelijke (o : Ondersteuningsverzoek) : Minister := o.door.minister

/-- **Twee ministers kijken mee.** Bij hulp met een bijzondere bevoegdheid geeft de ene kant toestemming en is de andere
verantwoordelijk. Dat zijn nooit dezelfde ministers. -/
theorem art86_tweeMinisters (o : Ondersteuningsverzoek) (hb : o.bijzondereBevoegdheid = true) (h : o.verlenen = true) :
    ∃ d v, o.toestemming = some (d, v) ∧ d.minister ≠ o.verantwoordelijke := by
  obtain ⟨d, v, b, n, a, r, t⟩ := o
  simp only [Ondersteuningsverzoek.verlenen, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  simp only at hb
  subst hb
  rcases h.2 with (h | h) | h
  · simp at h
  · exact ⟨_, _, h,
    by cases d <;> simp [Ondersteuningsverzoek.verantwoordelijke, Dienst.andere, Dienst.minister, Taakdrager.minister]⟩
  · exact ⟨_, _, h,
    by cases d <;> simp [Ondersteuningsverzoek.verantwoordelijke, Dienst.andere, Dienst.minister, Taakdrager.minister]⟩

/-- Art. 87: een voorgenomen activiteit die de andere dienst kan raken, meldt men tijdig; verzet de eigen taak zich, dan
overleggen de hoofden. -/
@[artikel "87" 1, artikel "87" 2]
def art87_voldaan (raaktAndere eigenTaakVerzetZich tijdigGeinformeerd hoofdenInOverleg : Bool) : Bool :=
  !raaktAndere || (if eigenTaakVerzetZich then hoofdenInOverleg else tijdigGeinformeerd)

/-- Zwijgen mag nooit zonder meer: wie niet informeert, moet in overleg. -/
theorem art87_nietZwijgen (e : Bool) : art87_voldaan true e false false = false := by cases e <;> rfl

/-! ## Hulp aan een buitenlandse dienst (art. 89 lid 4–6) -/

/-- Een verzoek van een buitenlandse dienst om technische of andere hulp. -/
@[artikel "89" 4, artikel "89" 5, artikel "89" 6]
structure BuitenlandsHulpverzoek where
  weging : Weging
  /-- Lid 4 onder a en b: de belangen zijn verenigbaar en de eigen taak verzet zich niet. -/
  passend : Bool
  /-- Lid 4, slot: de hulp laat de buitenlandse dienst zelfstandig gegevens verzamelen in Nederland. -/
  zelfstandigVerzamelenInNederland : Bool := false
  /-- Lid 5: ondertekend, met een nauwkeurige omschrijving en de reden. -/
  verzoekVolledig : Bool
  bijzondereBevoegdheid : Bool
  /-- Lid 6: het hoofd heeft mandaat. -/
  hoofdGemandateerd : Bool := false
  toestemming : Option Verlener
  deriving DecidableEq, Repr

/-- Art. 89 lid 5 en 6: wie toestemming kan geven. -/
@[artikel "89" 5, artikel "89" 6]
def BuitenlandsHulpverzoek.verleners (h : BuitenlandsHulpverzoek) : List Verlener :=
  .minister :: (if h.hoofdGemandateerd && !h.bijzondereBevoegdheid && !h.weging.risicos then [.hoofd] else [])

@[artikel "89" 4, artikel "89" 5, artikel "89" 6]
def BuitenlandsHulpverzoek.verlenen (h : BuitenlandsHulpverzoek) : Bool :=
  h.weging.relatie && h.passend && !h.zelfstandigVerzamelenInNederland && h.verzoekVolledig &&
    h.toestemming.any (h.verleners.contains ·)

/-- **Een buitenlandse dienst krijgt nooit de ruimte om hier zelf te verzamelen**, wat de minister er ook van vindt. En bij
risico's of bijzondere bevoegdheden beslist de minister zelf. -/
theorem art89_grenzen (h : BuitenlandsHulpverzoek) :
    (h.zelfstandigVerzamelenInNederland = true → h.verlenen = false) ∧
      ((h.bijzondereBevoegdheid = true ∨ h.weging.risicos = true) → h.verlenen = true → h.toestemming = some .minister) := by
  constructor
  · intro hz; simp [BuitenlandsHulpverzoek.verlenen, hz]
  · intro hb hv
    have hvl : h.verleners = [.minister] := by rcases hb with hb | hb <;> simp [BuitenlandsHulpverzoek.verleners, hb]
    simp only [BuitenlandsHulpverzoek.verlenen, hvl, Bool.and_eq_true] at hv
    have := hv.2
    cases ht : h.toestemming with
    | none => simp [ht] at this
    | some v => cases v <;> simp_all

/-! ## Hulp vragen aan een buitenlandse dienst (art. 90) -/

/-- Wat aan een buitenlandse dienst wordt gevraagd. -/
@[artikel "90" 1, artikel "90" 3, artikel "90" 5]
inductive Gevraagd where
  /-- Lid 2 en 3: hulp bij, of een handeling die overeenkomt met, een bijzondere bevoegdheid. -/
  | bevoegdheid (i : Inzet)
  /-- Iets anders wat de wet de dienst zelf toestaat. -/
  | andereWettigeHandeling
  /-- Lid 5: iets wat de dienst zelf volgens deze wet niet zou mogen. -/
  | buitenDeWet
  deriving DecidableEq, Repr

/-- Art. 90 lid 1–4: welke toestemmingen het verzoek nodig heeft; `none`: het verzoek mag niet. Past de hulp niet bij de
samenwerkingsrelatie, dan beslist "in afwijking van" lid 2 en 3 de minister. Voor een andere wettige handeling zegt lid 1 dat
toestemming nodig is "overeenkomstig dit artikel", maar het artikel wijst niemand aan; we lezen: de minister. -/
@[artikel "90" 1, artikel "90" 2, artikel "90" 3, artikel "90" 4, artikel "90" 5]
def Gevraagd.eisen (g : Gevraagd) (pastBijRelatie : Bool) : Option (List Eis) :=
  match g with
  | .buitenDeWet => none
  | .andereWettigeHandeling => some [⟨[.minister], .geen⟩]
  | .bevoegdheid i => some (if pastBijRelatie then i.eisen else [⟨[.minister], i.basiseis.geldigheid⟩])

/-- **Uitbesteden aan het buitenland is geen omweg.** Wat de dienst zelf niet mag, mag zij ook niet vragen; en wie voor een
eigen tap de minister nodig heeft, heeft die ook nodig om er een te vragen. -/
theorem art90_geenOmweg (i : Inzet) (p : Bool) : Gevraagd.buitenDeWet.eisen p = none ∧
    (Gevraagd.bevoegdheid i).eisen true = some i.eisen := ⟨rfl, rfl⟩

/-- **De letter van lid 4 laat de rechter wegvallen.** Zijn brieven van een journalist het doel, dan moet de rechtbank
toestemming geven. Past de gevraagde hulp niet bij de relatie met die dienst, wat juist risicovoller is, dan komt volgens lid
4 de minister in haar plaats. -/
theorem art90_lid4_zonderRechter (d : Dienst) (g : Grond) :
    let i := Inzet.mk d .brievenOpenen g (.journalist true)
    ((Gevraagd.bevoegdheid i).eisen true).any (·.any (·.door == [.rechtbankDenHaag])) = true ∧
      ((Gevraagd.bevoegdheid i).eisen false).any (·.any (·.door.contains .rechtbankDenHaag)) = false := by
  cases g <;> cases d <;> (try decide) <;> (rename_i t; cases t <;> decide)

/-- Art. 90 lid 3 letterlijk: gelden voor het verzoek alleen de regels uit § 3.2.5, 4.2 en 4.3, dan toetst de
toetsingscommissie (§ 3.2.2) niet. -/
@[artikel "90" 3]
def art90_lid3_toets (letterlijk : Bool) (b : Bevoegdheid) : Bool := !letterlijk && b.getoetst

/-- De lezingen verschillen voor elke getoetste bevoegdheid. In de letterlijke lezing zou de dienst een buitenlandse partner
om een tap kunnen vragen zonder toets vooraf. -/
theorem art90_lid3_toetsLetterlijk (b : Bevoegdheid) : art90_lid3_toets true b ≠ art90_lid3_toets false b ↔ b.getoetst = true :=
  by
  cases h : b.getoetst <;> simp [art90_lid3_toets, h]

/-! ## Politie, marechaussee en andere instanties (art. 91–94) -/

/-- De instanties waarvan het hoofd werk doet voor een dienst (art. 91 lid 1 en 92 lid 1). -/
@[artikel "91" 1, artikel "92" 1]
inductive Partner where
  | politieKorpschef | landelijkeEenheid | regionaleEenheid | marechaussee | belastingdienst | ind | arbeidsinspectie
  deriving DecidableEq, Repr

def Partner.alle : List Partner :=
  [.politieKorpschef, .landelijkeEenheid, .regionaleEenheid, .marechaussee, .belastingdienst, .ind, .arbeidsinspectie]

/-- Voor welke dienst zij werken: alle voor de AIVD, voor de MIVD alleen de marechaussee. -/
@[artikel "91" 1, artikel "92" 1]
def Partner.werktVoor (p : Partner) : Dienst → Bool
  | .aivd => true
  | .mivd => p == .marechaussee

/-- Art. 91 lid 3 en 92 lid 3: onder wiens verantwoordelijkheid. -/
@[artikel "91" 3, artikel "92" 3]
def Partner.verantwoordelijke (_ : Partner) (voor : Dienst) : Minister := voor.minister

/-- Art. 91 lid 2 en 92 lid 2: een ondergeschikte wordt aangewezen door de eigen minister, voor de AIVD in overeenstemming
met de minister van BZK. -/
@[artikel "91" 2, artikel "92" 2]
def art91_aanwijzingInOrde (voor : Dienst) (doorEigenMinister overeenstemmingBzk : Bool) : Bool :=
  doorEigenMinister && (voor == .mivd || overeenstemmingBzk)

/-- Een marechaussee heeft twee petten: wie voor de AIVD werkt, werkt onder BZK, terwijl zijn eigen minister die van Defensie
is. Zonder instemming van BZK kan die hem niet aanwijzen, en tijdens dat werk spoort hij niet op. -/
theorem marechaussee_tweePetten :
    Partner.marechaussee.verantwoordelijke .aivd = .binnenlandseZaken ∧ Partner.marechaussee.verantwoordelijke .mivd = .defensie ∧
      art91_aanwijzingInOrde .aivd true false = false ∧ art13_magOpsporen .aangewezenOndergeschikte true true = false := by decide

/-- Art. 91 lid 4 en 92 lid 4: hoofdstuk 7 van de Politiewet 2012 geldt niet voor dit werk. -/
@[artikel "91" 4, artikel "92" 4]
def politiewetH7Geldt (p : Partner) (voorDienst : Bool) : Bool :=
  !([Partner.politieKorpschef, .landelijkeEenheid, .regionaleEenheid, .marechaussee].contains p && voorDienst)

/-- Hoofdstuk 7 van de Politiewet 2012 gaat over klachten. Wie behandelt een klacht over een agent of marechaussee? `none`: niet de politie;
de klacht gaat volgens art. 114 van deze wet naar de minister en de klachtafdeling. -/
@[artikel "91" 4, artikel "92" 4]
def politieklacht (p : Partner) (voorDienst : Bool) (over : Politiewet2012.Klachtonderwerp) : Option Politiewet2012.Klachtbehandelaar :=
  if politiewetH7Geldt p voorDienst then some (Politiewet2012.art70_behandelaar over) else none

/-- **Wie over een agent klaagt, moet weten voor wie hij werkte.** Bij gewoon politiewerk is de politiechef aan zet; bij werk voor een dienst
niemand van de politie. -/
theorem politieklacht_perOpdracht :
    politieklacht .regionaleEenheid false .ambtenaarEenheid = some .politiechef ∧
      politieklacht .regionaleEenheid true .ambtenaarEenheid = none ∧
      politieklacht .marechaussee true .militair = none := by decide

/-- Voor een agent verschilt het per opdracht: tijdens werk voor de AIVD valt hoofdstuk 7 weg, en kan hij ook niet opsporen
(art. 13 lid 2). Een inspecteur van de belastingdienst staat niet in lid 4. -/
theorem politiewet_perOpdracht :
    politiewetH7Geldt .regionaleEenheid false = true ∧ politiewetH7Geldt .regionaleEenheid true = false ∧
      art13_magOpsporen .aangewezenOndergeschikte true true = false ∧ politiewetH7Geldt .belastingdienst true = true := by decide

/-- Art. 94 lid 1: ambtenaren van politie, marechaussee en belastingdienst melden wat een dienst kan interesseren aan hun
eigen hoofd, dat het onverwijld doorstuurt. -/
@[artikel "94" 1]
def Partner.meldplicht : Partner → Bool
  | .ind | .arbeidsinspectie => false
  | _ => true

/-- **De IND en de Arbeidsinspectie werken voor de AIVD, maar hun ambtenaren hebben geen meldplicht.** Art. 91 noemt ze, art.
94 niet. Informeren kan alleen op verzoek (art. 39) of door de aangewezen ondergeschikten. -/
theorem art94_zonderMeldplicht : Partner.alle.filter (fun p => p.werktVoor .aivd && !p.meldplicht) = [.ind,
    .arbeidsinspectie] := by decide

/-- Wie een gegeven aan een dienst meldt, en via wie (art. 93 lid 1 en 94). -/
@[artikel "93" 1, artikel "94" 1, artikel "94" 2]
inductive Meldweg where
  | viaCollegeVanProcureursGeneraal
  | viaEigenHoofd
  /-- Art. 94 lid 2: rechtstreeks en geautomatiseerd, met waarborgen bij of krachtens AMvB. -/
  | rechtstreeksGeautomatiseerd
  deriving DecidableEq, Repr

/-- Art. 93 lid 1 en 94: mag deze weg? `officier`: een lid van het openbaar ministerie; anders een ambtenaar van een partner. -/
@[artikel "93" 1, artikel "94" 1, artikel "94" 2]
def Meldweg.toegestaan (m : Meldweg) (melder : Option Partner) (waarborgenAmvb : Bool) : Bool :=
  match melder, m with
  | none, .viaCollegeVanProcureursGeneraal => true
  | some p, .viaEigenHoofd => p.meldplicht
  | some p, .rechtstreeksGeautomatiseerd => p.meldplicht && waarborgenAmvb
  | _, _ => false

/-- De officier kan niet rechtstreeks melden, ook niet geautomatiseerd: alleen art. 94 kent die mogelijkheid. -/
theorem art93_nietRechtstreeks (w : Bool) : Meldweg.rechtstreeksGeautomatiseerd.toegestaan none w = false ∧
    Meldweg.rechtstreeksGeautomatiseerd.toegestaan (some .belastingdienst) w = w := by cases w <;> decide

/-- Art. 93 lid 2: overleg op het hoogste niveau zodra de taken daartoe aanleiding geven. -/
@[artikel "93" 2]
def art93_lid2_voldaan (aanleiding overlegCollegeEnHoofd : Bool) : Bool := !aanleiding || overlegCollegeEnHoofd

/-- Het overleg hangt niet af van een melding: ook zonder gegevens om te delen kan het nodig zijn. -/
theorem art93_lid2_plicht (o : Bool) : art93_lid2_voldaan true o = o := by cases o <;> rfl

/-! ## Hulp aan en van de opsporing (art. 95) en samenwerkingsverbanden (art. 96) -/

/-- Wie wie helpt (art. 95). -/
@[artikel "95" 1, artikel "95" 2, artikel "95" 3]
inductive Hulprichting where
  /-- Lid 1: een dienst helpt de opsporing. -/
  | dienstHelptOpsporing
  /-- Lid 2: een landelijke eenheid van de politie helpt een dienst. -/
  | politieHelptDienst
  /-- Lid 3: de marechaussee helpt een dienst. -/
  | marechausseeHelptDienst
  deriving DecidableEq, Repr

/-- Aan wie het verzoek wordt gedaan: bij lid 1 de betrokken minister (via het openbaar ministerie), bij lid 2 V&J en bij lid
3 Defensie. -/
@[artikel "95" 1, artikel "95" 2, artikel "95" 3]
def Hulprichting.verzoekAan (h : Hulprichting) (d : Dienst) : Minister :=
  match h with
  | .dienstHelptOpsporing => d.minister
  | .politieHelptDienst => .veiligheidEnJustitie
  | .marechausseeHelptDienst => .defensie

/-- Een verzoek om hulp. -/
@[artikel "95"]
structure Hulpverzoek where
  richting : Hulprichting
  /-- Lid 1: ingediend via het aangewezen lid van het openbaar ministerie. -/
  viaOpenbaarMinisterie : Bool := false
  omschreven : Bool
  schriftelijk : Bool
  /-- Lid 4: mondeling bij spoed, zo spoedig mogelijk bevestigd. -/
  spoedEnBevestigd : Bool := false
  /-- Lid 4: gedaan door of namens het hoofd, in een geval dat de minister heeft bepaald. -/
  doorHoofd : Bool := false
  bepaaldGeval : Bool := false
  /-- Lid 1: toestemming van de betrokken minister of het hoofd. -/
  toestemming : Bool := false
  deriving DecidableEq, Repr

/-- Art. 95 lid 1–4. Spoed en het hoofd als verzoeker bestaan alleen voor een dienst die hulp vraagt. -/
@[artikel "95" 1, artikel "95" 2, artikel "95" 3, artikel "95" 4]
def Hulpverzoek.inOrde (h : Hulpverzoek) : Bool :=
  h.omschreven && match h.richting with
    | .dienstHelptOpsporing => h.schriftelijk && h.viaOpenbaarMinisterie && h.toestemming
    | _ => (h.schriftelijk || (h.doorHoofd && h.spoedEnBevestigd)) && (!h.doorHoofd || h.bepaaldGeval)

/-- **De politie kan niet even bellen om een tap van de AIVD.** De opsporing moet altijd schriftelijk en via het openbaar
ministerie; een dienst kan de politie bij spoed wel mondeling om hulp vragen. -/
theorem art95_ongelijk (h : Hulpverzoek) (hs : h.schriftelijk = false) (hr : h.richting = .dienstHelptOpsporing)
    : h.inOrde = false ∧
    (Hulpverzoek.mk .politieHelptDienst false true false true true true false).inOrde = true := by
  refine ⟨?_, by decide⟩
  simp [Hulpverzoek.inOrde, hr, hs]

/-- Vraagt de MIVD de marechaussee om hulp, dan vraagt de minister van Defensie het aan zichzelf (lid 3). -/
theorem art95_lid3_zelfdeMinister (d : Dienst) : (Hulprichting.marechausseeHelptDienst.verzoekAan d = d.minister) ↔
    d = .mivd := by cases d <;> decide

/-- Art. 96 lid 2: wat regels over een samenwerkingsverband in ieder geval bevatten. -/
@[artikel "96" 1, artikel "96" 2]
inductive Verbandsonderwerp where
  | doel | deelnemers | taakEnWerkwijze | afstemming | verantwoording
  deriving DecidableEq, Repr

/-- Art. 96: regels zijn mogelijk, niet verplicht; zijn ze er, dan zijn ze volledig. -/
@[artikel "96" 1, artikel "96" 2]
def art96_regelsInOrde (regels : Option (List Verbandsonderwerp)) : Bool :=
  regels.all fun l => [Verbandsonderwerp.doel, .deelnemers, .taakEnWerkwijze, .afstemming, .verantwoording].all (l.contains ·)

theorem art96_verantwoording (l : List Verbandsonderwerp) (h : art96_regelsInOrde (some l) = true) : .verantwoording ∈ l ∧
    art96_regelsInOrde none = true := by
  simp [art96_regelsInOrde] at h ⊢; exact h.2.2.2.2

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
