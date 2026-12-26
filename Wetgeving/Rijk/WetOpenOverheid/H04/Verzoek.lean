import Wetgeving.Rijk.WetOpenOverheid.H05.EigenVerstrekking

/-!
# Wet open overheid, art. 4.1–4.3, 4.4 lid 6 en 4.6: het verzoek

Bron: BWBR0045754, toestand 2026-08-15.
<https://wetten.overheid.nl/BWBR0045754/2026-08-15>

De beslistermijn staat in `Termijn.lean`, de vorm van de verstrekking (art. 4.5) in `H02/Reikwijdte.lean`.
-/

namespace Wetgeving.WetOpenOverheid

/-- Een verzoek om informatie (art. 4.1). -/
@[artikel "4.1"]
structure Verzoek where
  /-- Lid 4: de verzoeker noemt de aangelegenheid of het document. -/
  onderwerpVermeld : Bool
  /-- Lid 2: mondeling mag ook. -/
  schriftelijk : Bool := true
  /-- Lid 3: hoeft niet. -/
  belangGesteld : Bool := false
  /-- Lid 5: te algemeen geformuleerd (oordeel). -/
  teAlgemeen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4.1 lid 1 tot en met 4: het verzoek is goed gedaan. -/
@[artikel "4.1" 1, artikel "4.1" 2, artikel "4.1" 3, artikel "4.1" 4]
def Verzoek.inOrde (v : Verzoek) : Bool := v.onderwerpVermeld

/-- Alleen het onderwerp telt: een belang en een brief zijn niet nodig. -/
theorem art4_1_drempel (v : Verzoek) (s b : Bool) :
    ({ v with schriftelijk := s, belangGesteld := b } : Verzoek).inOrde = v.inOrde := rfl

/-- Hoe het gesprek over een te algemeen verzoek verliep (art. 4.1 lid 5 en 6). -/
@[artikel "4.1" 5, artikel "4.1" 6]
structure Precisering where
  ontvangen : Dag
  /-- Lid 5: de dag waarop het bestuursorgaan om precisering vroeg. -/
  gevraagd : Dag
  /-- Lid 5: het bestuursorgaan was de verzoeker behulpzaam. -/
  behulpzaam : Bool
  /-- Lid 6: de verzoeker werkte mee. -/
  meegewerkt : Bool
  /-- Lid 6: de dag waarop het verzoek is gepreciseerd of de termijn daarvoor ongebruikt verstreek. -/
  afgerond : Dag
  deriving DecidableEq, Repr

/-- Art. 4.1 lid 5: het bestuursorgaan vroeg binnen twee weken om precisering en hielp daarbij. -/
@[artikel "4.1" 5]
def Precisering.gevraagdInOrde (p : Precisering) : Bool := decide (p.gevraagd ≤ p.ontvangen + weken 2) && p.behulpzaam

/-- Art. 4.1 lid 5 en 6: mag het verzoek buiten behandeling blijven met een besluit dat op dag `besluit` is bekendgemaakt? Interpretatiekeuze:
wie zelf niet hielp of te laat vroeg, kan de verzoeker zijn houding niet tegenwerpen. -/
@[artikel "4.1" 5, artikel "4.1" 6]
def art4_1_lid6_magBuitenBehandeling (v : Verzoek) (p : Precisering) (besluit : Dag) : Bool :=
  v.teAlgemeen && p.gevraagdInOrde && !p.meegewerkt && decide (besluit ≤ p.afgerond + weken 2)

/-- **Een verzoeker die meewerkt, houdt recht op een inhoudelijk antwoord**, ook als zijn verzoek vaag begon. -/
theorem art4_1_meewerkenHelpt (v : Verzoek) (p : Precisering) (d : Dag) (h : p.meegewerkt = true) :
    art4_1_lid6_magBuitenBehandeling v p d = false := by simp [art4_1_lid6_magBuitenBehandeling, h]

/-- Art. 4.6: misbruik. -/
@[artikel "4.6"]
structure Misbruik where
  /-- De verzoeker heeft "kennelijk een ander doel" dan informatie krijgen (oordeel). -/
  anderDoel : Bool
  /-- "evident geen bestuurlijke aangelegenheid" (oordeel). -/
  geenBestuurlijkeAangelegenheid : Bool
  /-- Onverwijld besloten nadat het andere doel was gebleken (oordeel). -/
  onverwijldNaBlijken : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4.6: mag het verzoek onbehandeld blijven? Binnen twee weken na ontvangst, of later als het andere doel pas dan blijkt. -/
@[artikel "4.6"]
def art4_6_magBuitenBehandeling (m : Misbruik) (ontvangen besluit : Dag) : Bool :=
  (m.anderDoel || m.geenBestuurlijkeAangelegenheid) &&
    (decide (besluit ≤ ontvangen + weken 2) || (m.anderDoel && m.onverwijldNaBlijken))

/-- **Dat een verzoek niet over bestuur gaat, moet het bestuursorgaan binnen twee weken zeggen.** Alleen een verborgen bedoeling kan later
nog worden tegengeworpen. -/
theorem art4_6_laterAlleenBijAnderDoel (m : Misbruik) (o b : Dag) (h : art4_6_magBuitenBehandeling m o b = true) (hl : o + weken 2 < b) :
    m.anderDoel = true ∧ m.onverwijldNaBlijken = true := by
  have : ¬ b ≤ o + weken 2 := Nat.not_le.2 hl
  simp_all [art4_6_magBuitenBehandeling]

/-! ## Waar de informatie is (art. 4.1a, 4.2 en 4.2a) -/

/-- Waar de gevraagde informatie is (art. 4.2). -/
@[artikel "4.2" 1, artikel "4.2" 2, artikel "4.2" 3]
inductive Vindplek where
  | bijOrgaanZelf
  /-- Lid 1: bij een ander bestuursorgaan. -/
  | anderBestuursorgaan
  /-- Lid 2: bij iemand anders, terwijl zij volgens een wettelijk voorschrift bij het bestuursorgaan had moeten zijn. -/
  | hadHierMoetenZijn
  /-- Lid 3: bij de Staten-Generaal, vertrouwelijk verstrekt door de regering. -/
  | vertrouwelijkBijKamer
  deriving DecidableEq, Repr

/-- Wat het aangezochte orgaan moet doen. -/
@[artikel "4.2"]
inductive Vervolgstap where
  | beslissen
  /-- Mondeling verzoek: "zo nodig" verwijzen. -/
  | verwijzen
  | doorzendenAanOrgaan
  /-- De informatie vorderen bij wie haar heeft. -/
  | vorderen
  | doorzendenAanMinister
  deriving DecidableEq, Repr

/-- Art. 4.2: de vervolgstap. -/
@[artikel "4.2" 1, artikel "4.2" 2, artikel "4.2" 3]
def art4_2_vervolg (v : Verzoek) : Vindplek → Vervolgstap
  | .bijOrgaanZelf => .beslissen
  | .anderBestuursorgaan => if v.schriftelijk then .doorzendenAanOrgaan else .verwijzen
  | .hadHierMoetenZijn => .vorderen
  | .vertrouwelijkBijKamer => .doorzendenAanMinister

/-- Art. 8.5: alleen de vordering van art. 4.2 lid 2 kan het bestuursorgaan met een last onder dwangsom kracht bijzetten. -/
@[artikel "8.5", artikel "4.2" 2]
def art8_5_lastOnderDwangsom (s : Vervolgstap) : Bool := s == .vorderen

/-- **"Dat hebben wij niet" volstaat niet als het stuk er had moeten zijn.** Dan moet het bestuursorgaan het ophalen, zo nodig met een
dwangsom; bij een ander bestuursorgaan kan dat niet. -/
theorem art4_2_ophalen (v : Verzoek) (p : Vindplek) :
    art8_5_lastOnderDwangsom (art4_2_vervolg v p) = true ↔ p = .hadHierMoetenZijn := by
  obtain ⟨a, s, b, c⟩ := v; cases p <;> cases s <;> simp [art4_2_vervolg, art8_5_lastOnderDwangsom]

/-- Art. 4.1a: na ontvangst van het verzoek mag een document waarover het gaat niet verdwijnen, ook niet volgens een selectielijst. -/
@[artikel "4.1a"]
def art4_1a_magVernietigen (bewaartermijnVoorbij verzoekLoopt : Bool) : Bool := bewaartermijnVoorbij && !verzoekLoopt

vereist Archiefwet1995 art "3" voor art4_1a_magVernietigen omdat "de vernietiging van archiefbescheiden"

/-- Wat al weg had gemogen, blijft door een verzoek toch bewaard. -/
theorem art4_1a_verzoekBewaart (b : Bool) : art4_1a_magVernietigen b true = false := by simp [art4_1a_magVernietigen]

/-! ## De beslissing (art. 4.3 en 4.5 lid 2) -/

/-- Wat voor het besluit van belang is (art. 4.3 lid 2 en 3). -/
@[artikel "4.3" 2, artikel "4.3" 3]
structure Beslissing where
  /-- Het verzoek is geheel of gedeeltelijk afgewezen. -/
  afgewezen : Bool
  /-- b: de verzoeker vraagt om een schriftelijk besluit. -/
  schriftelijkGevraagd : Bool := false
  /-- c: alleen aan de verzoeker verstrekt, op deze grond. -/
  alleenAanVerzoeker : Option Verstrekkingsgrond := none
  /-- c: aan de verstrekking zijn voorwaarden verbonden. -/
  voorwaarden : Bool := false
  /-- d: de informatie gaat over of komt van derden. -/
  derden : Bool := false
  /-- d: de derden hebben verklaard geen behoefte te hebben aan een schriftelijk besluit. -/
  derdenZienAf : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4.3 lid 2: moet het besluit schriftelijk zijn? -/
@[artikel "4.3" 1, artikel "4.3" 2]
def Beslissing.schriftelijkVerplicht (b : Beslissing) (v : Verzoek) : Bool :=
  (b.afgewezen && (v.schriftelijk || b.schriftelijkGevraagd)) || (b.alleenAanVerzoeker.isSome && b.voorwaarden) || (b.derden && !b.derdenZienAf)

/-- Art. 4.3 lid 3: wordt een mondeling verzoek afgewezen, dan moet worden gewezen op de mogelijkheid van een schriftelijk besluit. -/
@[artikel "4.3" 3]
def Beslissing.wijzenOpSchriftelijk (b : Beslissing) (v : Verzoek) : Bool := b.afgewezen && !v.schriftelijk

/-- **Elke afwijzing komt op papier, of de verzoeker hoort dat hij dat kan vragen.** Tegen een mondelinge weigering staat dus niemand met
lege handen. -/
theorem art4_3_afwijzing (b : Beslissing) (v : Verzoek) (h : b.afgewezen = true) :
    b.schriftelijkVerplicht v = true ∨ b.wijzenOpSchriftelijk v = true := by
  cases hs : v.schriftelijk <;> simp [Beslissing.schriftelijkVerplicht, Beslissing.wijzenOpSchriftelijk, h, hs]

/-- Voorwaarden die strafbaar kunnen worden overtreden (art. 8.1), staan altijd in een schriftelijk besluit. -/
theorem art4_3_voorwaardenOpPapier (b : Beslissing) (v : Verzoek) (g : Verstrekkingsgrond) (hg : b.alleenAanVerzoeker = some g)
    (hv : b.voorwaarden = true) : b.schriftelijkVerplicht v = true := by simp [Beslissing.schriftelijkVerplicht, hg, hv]

/-- Art. 4.4 lid 6: een derde over wie de informatie gaat of van wie zij komt, hoort tegelijk met de verzoeker van het besluit. -/
@[artikel "4.4" 6]
def art4_4_lid6_derdeInlichten (overDerde vanDerde : Bool) : Bool := overDerde || vanDerde

/-- **Wie als derde van het besluit hoort, kan er ook een schriftelijk besluit over krijgen**, zelfs als alles mondeling ging en het verzoek is toegewezen. -/
theorem art4_4_lid6_opPapier (b : Beslissing) (v : Verzoek) (over van : Bool) (hd : b.derden = art4_4_lid6_derdeInlichten over van)
    (h : art4_4_lid6_derdeInlichten over van = true) (hz : b.derdenZienAf = false) : b.schriftelijkVerplicht v = true := by
  simp [Beslissing.schriftelijkVerplicht, hd, h, hz]

end Wetgeving.WetOpenOverheid
