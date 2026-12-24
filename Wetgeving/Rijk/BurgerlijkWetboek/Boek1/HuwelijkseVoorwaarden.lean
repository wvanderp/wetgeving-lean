import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verdeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVereisten

/-!
# Burgerlijk Wetboek Boek 1, titel 8: huwelijkse voorwaarden en verrekenbedingen (art. 1:114–1:143)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

Art. 1:131 (wie eigenaar is als niemand het kan bewijzen) staat bij art. 1:94 lid 8 in `Boek1/Gemeenschap.lean`. Afdeling 3 (giften bij huwelijkse voorwaarden) bestaat alleen uit vervallen artikelen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Maken en werken (art. 1:114–1:121) -/

/-- Huwelijkse voorwaarden. -/
@[artikel "1:114", artikel "1:115" 1, artikel "1:115" 2, artikel "1:117" 1, artikel "1:118"]
structure HuwelijkseVoorwaarden where
  notarieleAkte : Bool := true
  akteOp : Dag
  /-- De trouwdag. -/
  huwelijk : Dag
  /-- Art. 1:115 lid 2: door een gevolmachtigde; `some true` als de volmacht schriftelijk is en de bepalingen bevat. -/
  volmacht : Option Bool := none
  /-- Art. 1:117 en 1:118: wie voor het huwelijk toestemming nodig had, of onder curatele staat, had die ook hiervoor. -/
  toestemmingNodig : Bool := false
  toestemmingGegeven : Bool := false
  /-- Art. 1:120 lid 1: een latere dag, in de akte genoemd. -/
  laterAangewezen : Option Dag := none
  ingeschreven : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:115, 1:117 lid 1 en 1:118: geldig? Zonder notariële akte altijd nietig. -/
@[artikel "1:115" 1, artikel "1:115" 2, artikel "1:117" 1, artikel "1:118"]
def HuwelijkseVoorwaarden.geldig (v : HuwelijkseVoorwaarden) : Bool :=
  v.notarieleAkte && v.volmacht.getD true && (!v.toestemmingNodig || v.toestemmingGegeven)

/-- Art. 1:114, 1:117 lid 2 en 1:120 lid 1: vanaf wanneer zij werken: van vóór het huwelijk vanaf de trouwdag, van tijdens het huwelijk vanaf de dag na de akte of een latere dag uit de akte. -/
@[artikel "1:114", artikel "1:117" 2, artikel "1:120" 1]
def HuwelijkseVoorwaarden.werktVanaf (v : HuwelijkseVoorwaarden) : Dag :=
  if v.akteOp < v.huwelijk then v.huwelijk else max (v.akteOp + 1) (v.laterAangewezen.getD 0)

/-- **Huwelijkse voorwaarden werken nooit terug**: niet vóór de trouwdag en niet vóór de akte. -/
theorem art1_120_nietTerug (v : HuwelijkseVoorwaarden) : v.huwelijk ≤ v.werktVanaf ∧ v.akteOp < v.werktVanaf := by
  have k (a h l : Nat) : h ≤ (if a < h then h else max (a + 1) l) ∧ a < (if a < h then h else max (a + 1) l) := by split <;> omega
  exact k v.akteOp v.huwelijk (v.laterAangewezen.getD 0)

/-- Art. 1:116 lid 1 en 1:120 lid 2: tegen een derde die niets wist helpt alleen inschrijving in het huwelijksgoederenregister; tijdens het huwelijk gemaakte voorwaarden moeten er veertien dagen in staan. Waar en hoe het register wordt
gehouden regelt een AMvB (art. 1:116 lid 2 en 3). -/
@[artikel "1:116" 1, artikel "1:116" 2, artikel "1:116" 3, artikel "1:120" 2]
def HuwelijkseVoorwaarden.tegenDerde (v : HuwelijkseVoorwaarden) (onkundig : Bool) (op : Dag) : Bool :=
  v.geldig && decide (v.werktVanaf ≤ op) &&
    (!onkundig || v.ingeschreven.any fun d => if v.akteOp < v.huwelijk then decide (d ≤ op) else decide (d + 14 ≤ op))

/-- Art. 1:121: wat partijen niet kunnen afspreken. -/
@[artikel "1:121" 1, artikel "1:121" 3]
structure Beding where
  /-- Lid 1. -/
  strijdMetDwingendRechtZedenOfOrde : Bool := false
  /-- Lid 2: aandeel van de eerste in goederen en in schulden, in procenten; de tweede heeft de rest. -/
  aandeelGoederen : Nat := 50
  aandeelSchulden : Nat := 50
  /-- Lid 3: rechten uit ouderlijk gezag of van de langstlevende. -/
  wijktAfVanGezagOfLangstlevende : Bool := false
  deriving DecidableEq, Repr

/-- Lid 2: "Zij kunnen niet bepalen dat een hunner tot een groter aandeel in de schulden zal zijn gehouden, dan zijn aandeel in de goederen der gemeenschap beloopt." -/
@[artikel "1:121" 1, artikel "1:121" 2, artikel "1:121" 3]
def Beding.toegestaan (b : Beding) : Bool :=
  !b.strijdMetDwingendRechtZedenOfOrde && !b.wijktAfVanGezagOfLangstlevende &&
    decide (b.aandeelSchulden ≤ b.aandeelGoederen) && decide (100 - b.aandeelSchulden ≤ 100 - b.aandeelGoederen)

/-- **Lid 2 laat maar één verdeling van de schulden over: precies die van de goederen.** Wie minder schulden krijgt dan zijn aandeel, geeft de ander er meer, en dat verbiedt hetzelfde lid. -/
theorem art1_121_lid2_gelijk (b : Beding) (g : b.aandeelGoederen ≤ 100) (h : b.toegestaan = true) : b.aandeelSchulden = b.aandeelGoederen := by
  simp [Beding.toegestaan] at h; omega

/-! ## Verrekenbedingen (art. 1:132–1:143) -/

/-- Art. 1:132: afdeling 2 geldt voor elke plicht tot verrekening van inkomsten of vermogen; afwijken mag, tenzij een artikel dat verbiedt (art. 1:138 lid 2, 1:139 lid 3, 1:140 lid 3 en 1:143 lid 4). -/
@[artikel "1:132" 1, artikel "1:132" 2, artikel "1:138" 2, artikel "1:139" 3, artikel "1:140" 3, artikel "1:143" 4]
def art1_132_afwijkenMag (artikelnr : String) : Bool := !["1:138 lid 2", "1:139", "1:140", "1:143"].contains artikelnr

/-- Een post in het vermogen van een echtgenoot (art. 1:133 en 1:134). -/
@[artikel "1:133" 2, artikel "1:134"]
structure Vermogenspost where
  waarde : Nat
  tijdensVerrekenplicht : Bool := true
  /-- Erfenis, gift, de vruchten daarvan of een recht uit Boek 4. -/
  erfenisGiftOfBoek4 : Bool := false
  /-- De voorwaarden nemen erfenissen en giften toch mee. -/
  voorwaardenNemenErfenisMee : Bool := false
  /-- Art. 1:134: erflater of gever heeft verrekening uitgesloten. -/
  uitgeslotenDoorGever : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:133 lid 2 en 1:134: telt de post mee? -/
@[artikel "1:133" 2, artikel "1:134"]
def Vermogenspost.telt (p : Vermogenspost) : Bool :=
  p.tijdensVerrekenplicht && (!p.erfenisGiftOfBoek4 || (p.voorwaardenNemenErfenisMee && !p.uitgeslotenDoorGever))

@[artikel "1:133" 2]
def teVerrekenen (ps : List Vermogenspost) : Nat := ((ps.filter (·.telt)).map (·.waarde)).sum

/-- Art. 1:133 lid 1, 1:135 lid 1 en 1:137 lid 1 en 2: wederkerig en bij helfte, in geld. Wat de een de ander schuldig is wordt meteen verrekend; hier wat de eerste (`true`) of de tweede betaalt, en hoeveel. -/
@[artikel "1:133" 1, artikel "1:135" 1, artikel "1:137" 1, artikel "1:137" 2]
def art1_135_betaling (eerste tweede : Nat) : Bool × Nat := if tweede ≤ eerste then (true, (eerste - tweede) / 2) else (false, (tweede - eerste) / 2)

/-- **Na de verrekening hebben beiden evenveel** (op een cent afronding na). -/
theorem art1_135_gelijk (a b : Nat) (h : b ≤ a) :
    (art1_135_betaling a b).1 = true ∧ a - (art1_135_betaling a b).2 ≤ b + (art1_135_betaling a b).2 + 1 ∧ b + (art1_135_betaling a b).2 ≤ a - (art1_135_betaling a b).2 := by
  simp [art1_135_betaling, h]; omega

/-- Art. 1:135 lid 3: wie een goed opzettelijk verzwijgt of verstopt, betaalt de hele waarde in plaats van de helft. Lid 2 verklaart art. 3:181, 3:183 en 3:195–3:200 van toepassing: zie `art1_135_lid2_aantastbaar`. -/
@[artikel "1:135" 2, artikel "1:135" 3]
def art1_135_lid3_vergoeding (waarde : Nat) (opzettelijkVerzwegen : Bool) : Nat := if opzettelijkVerzwegen then waarde else waarde / 2

/-- **Verzwijgen loont nooit**: het kost minstens evenveel als eerlijk opgeven. -/
theorem art1_135_verzwijgen (w : Nat) : art1_135_lid3_vergoeding w false ≤ art1_135_lid3_vergoeding w true := by simp [art1_135_lid3_vergoeding]; omega

/-- Art. 1:135 lid 2 met art. 3:196 en 3:200: een verrekening die een echtgenoot voor meer dan een kwart benadeelt, is binnen drie jaar te vernietigen. -/
@[artikel "1:135" 2]
def art1_135_lid2_aantastbaar (t : Toedeling) (verrekend op : Dag) : Bool := t.vernietigbaar && decide (op ≤ vernietigingVerdelingLaatsteDag verrekend)

/-- **Ook wie bij de verrekening € 60.000 kreeg in plaats van € 100.000, is na drie jaar te laat.** -/
theorem art1_135_drieJaar (v op : Dag) (h : Kalender.jarenLater v 3 < op) : art1_135_lid2_aantastbaar { toekomend := 100000, gekregen := 60000 } v op = false := by
  simp [art1_135_lid2_aantastbaar, vernietigingVerdelingLaatsteDag, Nat.not_le.2 h]

vereist WetboekVanBurgerlijkeRechtsvordering art "677" voor art1_135_betaling omdat "art. 1:135 lid 2: verdeling volgens art. 677–680 Rv"

/-- Art. 1:136 lid 1: een goed dat deels met te verrekenen vermogen is gekocht, telt voor dat deel mee, naar de waarde van nu. Een schuld die ermee is afgelost telt mee als aanwending. -/
@[artikel "1:136" 1]
def art1_136_aandeel (waardeNu aangewend tegenprestatie : Nat) : Nat := waardeNu * aangewend / tegenprestatie

/-- Art. 1:136 lid 2: kan niemand bewijzen dat een goed niet verrekend hoeft te worden, dan telt het mee; niet ten nadele van schuldeisers. -/
@[artikel "1:136" 2]
def art1_136_lid2_telt (bewezenNietTeVerrekenen tegenoverSchuldeiser : Bool) : Bool := !bewezenNietTeVerrekenen && !tegenoverSchuldeiser

/-- Art. 1:137 lid 3: goederen in plaats van geld alleen als geld naar redelijkheid en billijkheid onaanvaardbaar zou zijn. -/
@[artikel "1:137" 3]
def art1_137_lid3_inNatura (geldOnaanvaardbaar : Bool) : Bool := geldOnaanvaardbaar

/-- Art. 1:138 lid 1, 2 en 3: slecht beheer van eigen goederen geeft geen schadevergoeding, maar één keer per jaar mag de ander een ondertekende opgave vragen; de rechtbank beslist geschillen. -/
@[artikel "1:138" 1, artikel "1:138" 2, artikel "1:138" 3]
def art1_138_opgaveVerschuldigd (vorige : Option Dag) (gevraagd : Dag) : Bool := vorige.all fun d => decide (Kalender.jarenLater d 1 ≤ gevraagd)

/-- Art. 1:139 lid 1: opheffing van de verrekenplicht: bij lichtvaardige schulden, verspilling of een geweigerde opgave. De schade staat bij `benadeling` (lid 2). -/
@[artikel "1:139" 1]
def art1_139_opheffen (lichtvaardigSchulden verspilling weigertOpgave : Bool) : Bool := lichtvaardigSchulden || verspilling || weigertOpgave

/-- Art. 1:140 lid 1 en 2: de rechter kan wegens gewichtige redenen uitstel of termijnen geven, met rente en zekerheid; ook aan erfgenamen. -/
@[artikel "1:140" 1, artikel "1:140" 2]
def art1_140_uitstel (verzoekVerrekenplichtige gewichtigeRedenen : Bool) : Bool := verzoekVerrekenplichtige && gewichtigeRedenen

/-! ### Periodieke verrekening (art. 1:141) -/

/-- Art. 1:141 lid 1 en 3: is er tijdens het huwelijk nooit afgerekend, dan wordt al het vermogen aan het einde vermoed uit te verrekenen inkomsten te zijn gevormd. `bewezenAnders`: het deel waarvan het tegendeel vaststaat of waarvoor
redelijkheid en billijkheid anders meebrengen. -/
@[artikel "1:141" 1, artikel "1:141" 3]
def art1_141_vermogen (nageleefd : Bool) (eindvermogen bewezenAnders : Nat) : Nat := if nageleefd then 0 else eindvermogen - bewezenAnders

/-- **Een vergeten jaarlijkse verrekening wordt een finale**: zonder tegenbewijs wordt aan het einde al het vermogen gedeeld. -/
theorem art1_141_vergeten (a b : Nat) :
    art1_135_betaling (art1_141_vermogen false a 0) (art1_141_vermogen false b 0) = art1_135_betaling a b := rfl

/-- Art. 1:141 lid 4 en 5: ingehouden winst van een onderneming telt mee als het beding ondernemingswinst omvat, voor zover dat in het maatschappelijk verkeer redelijk is; ook bij een onderneming op eigen naam. -/
@[artikel "1:141" 4, artikel "1:141" 5]
def art1_141_lid4_winst (bedingOmvatWinst beschiktOverWinstOfEigenNaam : Bool) (ingehouden redelijkDeel : Nat) : Nat :=
  if bedingOmvatWinst && beschiktOverWinstOfEigenNaam then min ingehouden redelijkDeel else 0

/-- Art. 1:141 lid 6: de vordering verjaart niet eerder dan drie jaar na het einde van het huwelijk of de inschrijving van de scheiding van tafel en bed. Verkorten mag niet. -/
@[artikel "1:141" 6]
def art1_141_lid6_verjaard (gewoneVerjaring einde op : Dag) : Bool := decide (max gewoneVerjaring (Kalender.jarenLater einde 3) < op)

/-! ### Finale verrekening (art. 1:142 en 1:143) -/

/-- Art. 1:142 lid 1: het moment waarop het te verrekenen vermogen wordt bepaald, en waarop een lopende periodieke plicht eindigt (art. 1:141 lid 2). De gevallen lopen gelijk met art. 1:99 lid 1. -/
@[artikel "1:142" 1, artikel "1:141" 2]
def art1_142_peildatum (e : Gemeenschapseinde) (afgesproken : Option Dag := none) : Dag :=
  match e with
  | .verzoek .. | .wederzijdsGoedvinden .. => afgesproken.getD e.ontbondenOp
  | _ => e.ontbondenOp

/-- **Lid 2 laat een andere peildatum toe voor b tot en met f, niet bij overlijden, vermissing of huwelijkse voorwaarden.** Zonder afspraak valt de datum samen met die van de gemeenschap. -/
@[artikel "1:142" 2]
theorem art1_142_alsGemeenschap (e : Gemeenschapseinde) (d : Dag) (x : Dag) :
    art1_142_peildatum e = e.ontbondenOp ∧ art1_142_peildatum (.overlijden d) (some x) = d := by
  cases e <;> simp [art1_142_peildatum, Gemeenschapseinde.ontbondenOp]

/-- Art. 1:143 lid 1–3: vanaf dat moment kan ieder een beschrijving van het vermogen van de ander vragen; na overlijden ook tegen de erfgenamen. -/
@[artikel "1:143" 1, artikel "1:143" 2, artikel "1:143" 3]
def art1_143_beschrijving (e : Gemeenschapseinde) (op : Dag) : Bool := decide (art1_142_peildatum e ≤ op)

vereist WetboekVanBurgerlijkeRechtsvordering art "671" voor art1_143_beschrijving omdat "art. 1:143 lid 2: de boedelbeschrijving volgens art. 671–676 en 679 Rv"

end Wetgeving.BurgerlijkWetboek
