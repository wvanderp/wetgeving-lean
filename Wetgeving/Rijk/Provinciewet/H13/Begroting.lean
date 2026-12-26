import Wetgeving.Rijk.Gemeentewet.H13.Begroting
import Wetgeving.Rijk.Provinciewet.H02.Vergadering

/-!
# Provinciewet, hoofdstuk XIII: de begroting en haar goedkeuring (art. 193–199 en 207–215)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De toezichthouder is hier de minister van BZK, waar dat bij een gemeente gedeputeerde staten zijn. Bedragen zijn in hele euro's. Art. 200, 206 en 208 zijn vervallen; art. 192 ook.
-/

namespace Wetgeving.Provinciewet

/-! ## Art. 193–196: vaststellen en inzenden -/

/-- Art. 193 lid 2: "structureel en reëel in evenwicht". Interpretatiekeuze, als bij de Gemeentewet: structurele baten dekken de structurele lasten, op reële ramingen. -/
@[artikel "193" 2]
def inEvenwicht (b : Gemeentewet.Begrotingsjaar) : Bool := b.reeel && decide (b.structureleLasten ≤ b.structureleBaten)

/-- Art. 193 lid 2 en 207 lid 1: aannemelijk is dat het evenwicht in de eerstvolgende jaren tot stand komt: het laatste jaar van de meerjarenraming is in evenwicht. -/
@[artikel "193" 2, artikel "207" 1]
def herstelAannemelijk (b : Gemeentewet.Begroting) : Bool := b.volgende.getLast?.any inEvenwicht

/-- Art. 193 lid 2: provinciale staten mogen deze begroting zo vaststellen. -/
@[artikel "193" 2]
def evenwichtVoldoet (b : Gemeentewet.Begroting) : Bool := inEvenwicht b.dit || herstelAannemelijk b

/-- Een tekort nu mag als het laatste jaar van de raming sluit; een sluitend jaar halverwege helpt niet als het daarna weer misgaat. -/
theorem evenwicht_raming : let goed : Gemeentewet.Begrotingsjaar := ⟨100, 100, true⟩; let slecht : Gemeentewet.Begrotingsjaar := ⟨90, 100, true⟩
    evenwichtVoldoet ⟨2027, slecht, [slecht, slecht, goed]⟩ = true ∧ evenwichtVoldoet ⟨2027, slecht, [goed, goed, slecht]⟩ = false ∧ evenwichtVoldoet ⟨2027, goed, [slecht]⟩ = true ∧
    evenwichtVoldoet ⟨2027, ⟨100, 100, false⟩, []⟩ = false := by decide

/-- Art. 194 lid 1: het ontwerp is compleet: met toelichting en een raming voor ten minste drie volgende jaren. -/
@[artikel "194" 1]
def ontwerpCompleet (b : Gemeentewet.Begroting) (toelichting : Bool) : Bool := toelichting && decide (3 ≤ b.volgende.length)

/-- Twee jaar vooruitkijken is te kort. -/
theorem ontwerpCompleet_drieJaar (j : Nat) (x : Gemeentewet.Begrotingsjaar) (t : Bool) : ontwerpCompleet ⟨j, x, [x, x, x]⟩ t = t ∧ ontwerpCompleet ⟨j, x, [x, x]⟩ t = false := by cases t <;> exact ⟨rfl, rfl⟩

/-- Art. 193 lid 1, 3 en 4: lasten kunnen in het kalenderjaar worden genomen tot het bedrag op de begroting, behalve met toestemming (art. 212) of bij dringende spoed (art. 213). -/
@[artikel "193" 1, artikel "193" 3, artikel "193" 4]
def art193_lid3_magLasten (begroot alGenomen nieuw : Nat) (toestemmingOfSpoed : Bool) : Bool := decide (alGenomen + nieuw ≤ begroot) || toestemmingOfSpoed

/-- Art. 194 lid 2 en 3, 196 lid 2 en 201 lid 3: beraadslagen kan niet eerder dan twee weken na de openbare kennisgeving; alleen een wijziging bij dringende spoed kan eerder. -/
@[artikel "194" 2, artikel "194" 3, artikel "196" 2, artikel "201" 3]
def beraadslagingToegestaan (kennisgeving beraadslaging : Dag) (wijzigingMetDringendeSpoed : Bool := false) : Bool := decide (kennisgeving + weken 2 ≤ beraadslaging) || wijzigingMetDringendeSpoed

/-- Art. 195 lid 1: vastgesteld in het jaar vóór het begrotingsjaar. -/
@[artikel "195" 1]
def tijdigVastgesteld (p : Gemeentewet.Begrotingsprocedure) : Bool := p.begroting.jaar == p.vaststelling.jaar + 1

/-- Art. 195 lid 2: de laatste dag van inzending aan de minister: twee weken na de vaststelling, en in elk geval 14 november. -/
@[artikel "195" 2]
def inzendenUiterlijk (p : Gemeentewet.Begrotingsprocedure) : Dag := min (Datum.nr ⟨p.begroting.jaar - 1, 11, 14⟩) (p.vaststelling.nr + weken 2)

/-- Art. 195 lid 2: op tijd ingezonden. -/
@[artikel "195" 2]
def tijdigIngezonden (p : Gemeentewet.Begrotingsprocedure) : Bool := decide (p.vaststelling.nr ≤ p.inzending.nr) && decide (p.inzending.nr ≤ inzendenUiterlijk p)

/-- Stellen provinciale staten de begroting na 14 november vast, dan is zij op tijd vastgesteld en toch altijd te laat ingezonden. -/
theorem inzenden_teLaat (p : Gemeentewet.Begrotingsprocedure) (h : Datum.nr ⟨p.begroting.jaar - 1, 11, 14⟩ < p.vaststelling.nr) : tijdigIngezonden p = false := by
  have h2 : inzendenUiterlijk p ≤ Datum.nr ⟨p.begroting.jaar - 1, 11, 14⟩ := Nat.min_le_left _ _
  have h3 : ¬ (p.vaststelling.nr ≤ p.inzending.nr ∧ p.inzending.nr ≤ inzendenUiterlijk p) := fun ⟨a, b⟩ => absurd (Nat.lt_of_lt_of_le h (Nat.le_trans a (Nat.le_trans b h2))) (Nat.lt_irrefl _)
  simp only [tijdigIngezonden, ← Bool.decide_and]; exact decide_eq_false h3

/-- Art. 196 lid 1: wijzigen kan "tot uiterlijk het eind van het desbetreffende begrotingsjaar". -/
@[artikel "196" 1]
def art196_magWijzigen (begrotingsjaar : Nat) (besluit : Datum) : Bool := decide (besluit.nr ≤ Datum.nr ⟨begrotingsjaar, 12, 31⟩)

/-! ## Art. 197–199: verplichte uitgaven -/

/-- Art. 197: is dit een verplichte uitgave? Schulden, wat de wet oplegt en medebewind; dat laatste voor zover anderen niet betalen. -/
@[artikel "197"]
def art197_verplicht (u : Gemeentewet.VerplichteUitgave) (tenLasteVanAnderen : Bool) : Bool :=
  match u with
  | .schulden | .opgelegd => true
  | .medebewind => !tenLasteVanAnderen

/-- Art. 198 lid 1: brengt de minister de uitgave op de begroting? Als zij verplicht is en provinciale staten weigeren. -/
@[artikel "198" 1]
def art198_ministerBegroot (u : Gemeentewet.VerplichteUitgave) (tenLasteVanAnderen statenWeigeren : Bool) : Bool := art197_verplicht u tenLasteVanAnderen && statenWeigeren

/-- Art. 198 lid 2: weigeren provinciale staten ook dekking, dan vermindert de minister eerst de post onvoorzien, en alleen als die niet genoeg is andere niet-verplichte uitgaven. -/
@[artikel "198" 2]
def art198_dek (r : Gemeentewet.Dekkingsruimte) (tekort : Nat) : Gemeentewet.Dekkingsruimte :=
  if tekort ≤ r.onvoorzien then ⟨r.onvoorzien - tekort, r.nietVerplicht⟩ else ⟨0, r.nietVerplicht - (tekort - r.onvoorzien)⟩

/-- Art. 199: de minister kan de bevoegde provinciale ambtenaar zo nodig de betaling opdragen van een verplichte uitgave die op de begroting staat. -/
@[artikel "199"]
def art199_magOpdragen (verplichteUitgave opBegroting nodig : Bool) : Bool := nodig && verplichteUitgave && opBegroting

/-- **Rente en aflossing betaalt een provincie altijd, desnoods op bevel van de minister.** Medebewind dat een ander betaalt, is geen verplichte uitgave. -/
theorem verplichteUitgaven (a w : Bool) : art198_ministerBegroot .schulden a w = w ∧ art198_ministerBegroot .opgelegd a w = w ∧ art198_ministerBegroot .medebewind a w = (!a && w) := by cases a <;> cases w <;> decide

/-! ## Art. 207 en 209: wanneer goedkeuring nodig is -/

/-- Art. 207 lid 1–5: is goedkeuring door de minister nodig op deze dag? Van rechtswege als het evenwicht ontbreekt en herstel niet aannemelijk is, of omdat hij dat besluit na te late stukken; in beide gevallen alleen met bericht
vóór het begrotingsjaar. Het eerste kan hij intrekken. -/
@[artikel "207" 1, artikel "207" 2, artikel "207" 3, artikel "207" 4, artikel "207" 5]
def goedkeuringNodig (o : Gemeentewet.Toezichtoordeel) (jaar : Nat) (dag : Datum) : Bool :=
  let voorJaar (d : Option Datum) := d.any fun d => decide (d.jaar < jaar)
  (voorJaar o.mededeling && !(o.inEvenwicht || o.herstelAannemelijk) && !o.ingetrokken.any (fun d => decide (d.nr ≤ dag.nr))) || (voorJaar o.besluit && (o.begrotingTeLaat || o.jaarrekeningTeLaat))

/-- **Zwijgt de minister tot 1 januari, dan is geen goedkeuring nodig, hoe slecht de begroting ook is.** Een te late jaarrekening van twee jaar terug kan al genoeg zijn om de begroting onder toezicht te brengen. -/
theorem goedkeuring_wanneer (d : Datum) : let slecht : Gemeentewet.Toezichtoordeel := { inEvenwicht := false, herstelAannemelijk := false }
    goedkeuringNodig slecht 2027 d = false ∧ goedkeuringNodig { slecht with mededeling := some ⟨2026, 12, 31⟩ } 2027 d = true ∧ goedkeuringNodig { slecht with mededeling := some ⟨2027, 1, 1⟩ } 2027 d = false ∧
    goedkeuringNodig { inEvenwicht := true, herstelAannemelijk := true, jaarrekeningTeLaat := true, besluit := some ⟨2026, 12, 1⟩ } 2027 d = true ∧
    goedkeuringNodig { inEvenwicht := true, herstelAannemelijk := false, mededeling := some ⟨2026, 12, 1⟩, besluit := some ⟨2026, 12, 1⟩ } 2027 d = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 207 lid 2 onder b: van welk begrotingsjaar af een te late jaarrekening gevolgen heeft: "het tweede aan het begrotingsjaar voorafgaande jaar". -/
@[artikel "207" 2]
def art207_lid2_b_begrotingsjaar (boekjaar : Nat) : Nat := boekjaar + 2

/-- Een jaarrekening over 2025 die te laat komt, raakt de begroting van 2027. -/
theorem art207_lid2_b_voorbeeld : art207_lid2_b_begrotingsjaar 2025 = 2027 := rfl

/-- Art. 209: waar staat welke provincies onder goedkeuring vallen: de minister maakt het bij de aanvang van het begrotingsjaar bekend in de Staatscourant. -/
@[artikel "209"]
def art209_bekend (onderGoedkeuring inStaatscourantBijAanvang : Bool) : Bool := !onderGoedkeuring || inStaatscourantBijAanvang

/-- Alleen een provincie onder toezicht hoeft erin te staan. -/
theorem art209_alleenToezicht (s : Bool) : art209_bekend false s = true ∧ art209_bekend true s = s := by cases s <;> decide

/-! ## Art. 210–213: goedkeuring, toestemming en spoed -/

/-- Art. 210 en 212 lid 2: goedkeuring onthouden of toestemming weigeren kan alleen wegens strijd met het recht of met het algemene financiële belang. -/
@[artikel "210", artikel "212" 2]
def financieleOnthouding (strijdMetRecht strijdMetAlgemeenFinancieelBelang : Bool) : Bool := Awb.Onthouding.toegestaan { strijdMetRecht, wettelijkeGrond := strijdMetAlgemeenFinancieelBelang }

/-- Art. 211 lid 1 met art. 10:31 Awb: de laatste dag om over een al ingezonden begroting te beslissen, gerekend vanaf het besluit van art. 207. -/
@[artikel "211" 1]
def art211_lid1_uiterlijk (ingezonden besluit207 : Dag) : Option Dag := Awb.art10_31_uiterlijk (max ingezonden besluit207)

/-- Art. 211 lid 2 met art. 10:31 Awb: voor een begrotingswijziging begint de termijn pas na de goedkeuring van de begroting; `none` zolang die er niet is. -/
@[artikel "211" 2]
def art211_lid2_uiterlijk (aangeboden : Dag) : Option Dag → Option Dag
  | none => none
  | some begrotingGoedgekeurd => Awb.art10_31_uiterlijk (max aangeboden begrotingGoedgekeurd)

/-- Art. 211 lid 3: de minister kan bij de goedkeuring soorten wijzigingen vrijstellen. -/
@[artikel "211" 3]
def art211_lid3_goedkeuringNodig {S : Type} [BEq S] (vrijgesteld : List S) (soort : S) : Bool := !vrijgesteld.contains soort

/-- Art. 212 lid 1, 3 en 5: mag de verplichting op deze dag worden aangegaan zolang de begroting niet is goedgekeurd? Voor een vrijgesteld bedrag, met toestemming, of als er twee maanden na de verzending geen besluit is verzonden. -/
@[artikel "212" 1, artikel "212" 3, artikel "212" 5]
def art212_magAangaan (a : Gemeentewet.Toestemmingsaanvraag) (dag : Dag) : Bool :=
  decide (a.bedrag ≤ a.vrijgesteldTot) || (AlgemeneTermijnenwet.einddag a.verzonden (.maanden 2)).any fun uiterlijk =>
    match a.besluit with
    | some (verzonden, toegestaan) => if verzonden ≤ uiterlijk then toegestaan && decide (verzonden ≤ dag) else decide (uiterlijk < dag)
    | none => decide (uiterlijk < dag)

/-- Art. 212 lid 4: aan toestemming kan de minister voorschriften verbinden. Bij goedkeuring kan dat niet (art. 10:29 lid 2 Awb). -/
@[artikel "212" 4]
def art212_lid4_voorschriften (isToestemming : Bool) : Bool := isToestemming || Awb.Goedkeuringsbesluit.toegestaan true true .tijdelijkVoorwaardelijkOfIntrekking

theorem art212_lid4_alleenToestemming : art212_lid4_voorschriften true = true ∧ art212_lid4_voorschriften false = false := by decide

/-- Art. 213 lid 1 en 2: is het besluit om bij dringende spoed een verplichting aan te gaan geldig? Bij hoofdelijke oproeping aangenomen en terstond naar de minister gezonden. -/
@[artikel "213" 1, artikel "213" 2]
def art213_geldig (b : Gemeentewet.Spoedbesluit) : Bool := b.dringendeSpoed && b.hoofdelijk && b.toegezonden && art32_uitkomst b.stemming == .aangenomen

/-- Elke eis telt; een staking van stemmen is geen besluit. -/
theorem art213_elkeEis (d h t : Bool) : art213_geldig ⟨d, h, ⟨39, 39, 0, 20, 19, 0⟩, t⟩ = (d && h && t) ∧ art213_geldig ⟨true, true, ⟨39, 38, 0, 19, 19, 0⟩, true⟩ = false := by cases d <;> cases h <;> cases t <;> decide

/-! ## Art. 214 en 215: aansprakelijkheid en extra toezicht -/

/-- Art. 214 lid 1: het gelijke deel dat elk statenlid dat voor stemde moet betalen als de goedkeuring uitblijft, in centen naar boven afgerond. -/
@[artikel "214" 1]
def art214_deelPerLid (voorstemmers verplichtingInCenten : Nat) : Nat := (verplichtingInCenten + voorstemmers - 1) / voorstemmers

/-- Art. 214 lid 1 en 2: vanaf wanneer het besluit tot aansprakelijkstelling werkt: genomen binnen een maand nadat de onthouding onherroepelijk is, en pas na de beroepstermijn of de beslissing op beroep. -/
@[artikel "214" 1, artikel "214" 2]
def art214_werktVanaf (onthoudingOnherroepelijk besluit eindeBeroepstermijn : Dag) (beslissingBeroep : Option (Option Dag)) : Option Dag :=
  if (AlgemeneTermijnenwet.einddag onthoudingOnherroepelijk (.maanden 1)).any (besluit ≤ ·) then beslissingBeroep.getD (some (eindeBeroepstermijn + 1)) else none

/-- Art. 214 lid 3: vordert de minister het geld zelf, namens en ten laste van de provincie? Zo nodig. -/
@[artikel "214" 3]
def art214_lid3_ministerVordert (nodig : Bool) : Bool := nodig

/-- **Een statenlid kan persoonlijk opdraaien voor een spoeduitgave**: bij een miljoen euro en twintig voorstemmers € 50.000 ieder. Wie tegen stemde, betaalt niets. -/
theorem art214_miljoen (n : Bool) : art214_deelPerLid 20 100000000 = 5000000 ∧ art214_deelPerLid 3 100 = 34 ∧ art214_lid3_ministerVordert n = n := ⟨by decide, by decide, rfl⟩

/-- Art. 215: de laatste dag waarop gedeputeerde staten een aangewezen beslissing met financiële gevolgen naar de minister sturen: twee weken, als de begroting onder goedkeuring valt. -/
@[artikel "215"]
def art215_uiterlijk (onderGoedkeuring aangewezen financieleGevolgen : Bool) (beslissing : Dag) : Option Dag :=
  if financieleGevolgen && onderGoedkeuring && aangewezen then AlgemeneTermijnenwet.einddag beslissing (.weken 2) else none

end Wetgeving.Provinciewet
