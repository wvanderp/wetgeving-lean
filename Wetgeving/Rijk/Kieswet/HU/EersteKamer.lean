import Wetgeving.Rijk.Kieswet.HP.Kandidaten

/-!
# Kieswet, afdeling III (hoofdstukken Q–Ua) en Ya § 4: de verkiezing van de Eerste Kamer

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`).

De leden van provinciale staten en de kiescolleges kiezen de Eerste Kamer. Hun stem weegt naar het aantal
inwoners: de stemwaarde (art. U 2). De zetelverdeling zelf staat in `HP/Zetelverdeling.lean`, de kalender
in `HC/Zittingsduur.lean` en het onderzoek van de lijsten in `HI/Onderzoek.lean`.
-/

namespace Wetgeving.Kieswet

/-! ## Art. T 4–T 8: de stemming in de statenvergadering -/

/-- Art. T 3: de voorzitter en drie leden vormen het stembureau. -/
@[artikel "T 3"]
def art_T3_stembureau : Nat := 1 + 3

/-- Art. T 4 lid 2: hoeveel volmachten een statenlid mag aannemen. Voor een gewone kiezer zijn het er
twee (art. L 4). -/
@[artikel "T 4" 2]
def art_T4_lid2_maximumVolmachten : Nat := 1

/-- Art. T 4 lid 2 en Ua 3 lid 1: de mededeling om bij volmacht te stemmen. -/
@[artikel "T 4" 2, artikel "Ua 3" 1]
structure VolmachtStatenlid where
  voorAanvangZitting : Bool
  schriftelijk : Bool
  /-- Alleen voor een kiescollegelid dat verhinderd is om fysiek deel te nemen (art. Ua 3 lid 1). -/
  elektronischKiescollege : Bool := false
  /-- De gemachtigde is lid van dezelfde staten en bereid. -/
  gemachtigdeBereidLid : Bool
  /-- Aanwijzingen die de gemachtigde al heeft aangenomen. -/
  alAangenomen : Nat := 0
  deriving DecidableEq, Repr

@[artikel "T 4" 2, artikel "Ua 3" 1]
def art_T4_lid2_geldig (v : VolmachtStatenlid) : Bool :=
  v.voorAanvangZitting && (v.schriftelijk || v.elektronischKiescollege) && v.gemachtigdeBereidLid &&
    decide (v.alAangenomen < art_T4_lid2_maximumVolmachten)

/-- Art. T 6 lid 2: de stemming is nietig bij meer stembiljetten dan aanwezige leden en gemachtigden. -/
@[artikel "T 6"]
def art_T6_nietig (ingeleverd aanwezig aanwezigeGemachtigden : Nat) : Bool :=
  decide (aanwezig + aanwezigeGemachtigden < ingeleverd)

/-- Art. T 9: bij twijfel beslist de vergadering, bij staken de voorzitter. -/
@[artikel "T 9"]
def art_T9_beslissing (voor tegen : Nat) (voorzitter : Bool) : Bool :=
  if voor = tegen then voorzitter else decide (tegen < voor)

/-! ## Art. U 2, Ya 31e en Ua 4: de stemwaarde -/

/-- Rekenkundig afronden van `a / b`: een breuk van 1/2 of meer naar boven. -/
def afgerond (a b : Nat) : Nat := (2 * a + b) / (2 * b)

/-- De afronding ligt hooguit een half van de breuk af. -/
theorem afgerond_juist (a b : Nat) (hb : 0 < b) :
    2 * a < 2 * b * afgerond a b + b ∧ 2 * b * afgerond a b ≤ 2 * a + b := by
  unfold afgerond
  have h1 := Nat.div_add_mod (2 * a + b) (2 * b)
  have h2 := Nat.mod_lt (2 * a + b) (y := 2 * b) (by omega)
  generalize 2 * b * ((2 * a + b) / (2 * b)) = q at *
  omega

/-- Art. U 2 lid 1 (en Ya 31e voor de openbare lichamen): inwonertal gedeeld door honderd maal het aantal
leden van de staten of het kiescollege, afgerond. -/
@[artikel "U 2" 1, artikel "Ya 31e"]
def art_U2_stemwaarde (inwoners leden : Nat) : Nat := afgerond inwoners (100 * leden)

/-- Art. Ua 4 lid 1: de stemwaarde van een lid van het kiescollege voor niet-ingezetenen: geregistreerde
kiezers gedeeld door honderd maal het aantal leden, maal inwoners van Nederland per kiesgerechtigde. -/
@[artikel "Ua 4" 1]
def art_Ua4_stemwaarde (geregistreerd leden inwonersNederland kiesgerechtigden : Nat) : Nat :=
  afgerond (geregistreerd * inwonersNederland) (100 * leden * kiesgerechtigden)

/-- Art. U 2 lid 2 en 3 en Ua 4 lid 3 en 5: de peildatum van de bevolkingscijfers. Na een ontbinding, als de
cijfers per 1 januari drie weken voor de kandidaatstelling nog niet openbaar zijn, telt de eerste dag van
de vierde maand voor de maand van de kandidaatstelling. -/
@[artikel "U 2" 3, artikel "Ua 4" 5]
def art_U2_peildatum (kandidaatstelling : Datum) (naOntbinding cijfersOpTijdOpenbaar : Bool) : Datum :=
  if naOntbinding && !cijfersOpTijdOpenbaar then
    if 4 < kandidaatstelling.maand then ⟨kandidaatstelling.jaar, kandidaatstelling.maand - 4, 1⟩
    else ⟨kandidaatstelling.jaar - 1, kandidaatstelling.maand + 8, 1⟩
  else ⟨kandidaatstelling.jaar, 1, 1⟩

/-- Art. U 3: het gewogen stemcijfer van een lijst: per provincie de stemmen maal de stemwaarde. -/
@[artikel "U 3"]
def art_U3_gewogen (perProvincie : List (Nat × Nat)) : Nat := (perProvincie.map fun (s, w) => s * w).sum

/-! ## Toets: de Eerste Kamer van 30 mei 2023

Inwonertallen, stemwaarden, stemcijfers en zetels: <https://nl.wikipedia.org/wiki/Eerste_Kamerverkiezingen_2023>. -/

/-- Inwoners op 1 januari 2023, leden en de vastgestelde stemwaarde per provincie en openbaar lichaam. -/
def stemwaarden2023 : List (Nat × Nat × Nat) := [
  (3804737, 55, 692), (2956223, 55, 537), (2626368, 55, 478), (2133751, 55, 388), (1387657, 49, 283),
  (1184551, 47, 252), (1128334, 47, 240), (659612, 43, 153), (596163, 43, 139), (502120, 43, 117),
  (444850, 41, 109), (391142, 39, 100), (24090, 9, 27), (3293, 5, 7), (2035, 5, 4)]

/-- Art. U 2 geeft alle vastgestelde stemwaarden. -/
theorem stemwaarden2023_juist : stemwaarden2023.all (fun (i, l, w) => art_U2_stemwaarde i l == w) = true := by
  decide

/-- De kiesgerechtigden voor de staten en de kiescolleges in Caribisch Nederland in 2023. -/
def kiesgerechtigden2023 : Nat :=
  2747402 + 2102298 + 1987470 + 1618965 + 1033686 + 913363 + 873557 + 519118 + 462817 + 399405 + 313632 +
    294064 + 14620 + 1941 + 917

/-- Art. Ua 4: 37.455 geregistreerde kiezers en 25 leden geven stemwaarde 20. Het inwonertal van Nederland is hier de som van de provincies. -/
theorem stemwaarde2023_nietIngezetenen : art_Ua4_stemwaarde 37455 25 ((stemwaarden2023.take 12).map (·.1)).sum kiesgerechtigden2023 = 20 := by
  decide

/-- De gewogen stemcijfers van de zestien lijsten van 30 mei 2023. -/
def eersteKamer2023 : List Lijst :=
  [36976, 22194, 17313, 15862, 13136, 11144, 10922, 8560, 8289, 7404, 6595, 4866, 4826, 4436, 3264,
    3183].map (⟨·, 50⟩)

set_option maxRecDepth 20000 in
/-- Art. U 7–U 9 geven de vastgestelde 75 zetels. -/
theorem eersteKamer2023_uitslag : zetelverdeling .eersteKamer 75 eersteKamer2023 =
    [16, 10, 7, 7, 6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1] := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Het stembureau van de staten kan staken, een gewoon stembureau in kleinste bezetting niet.** De voorzitter en drie leden zijn met zijn vieren, en vier is even; daarom geeft art.
T 9 bij staken de voorzitter de doorslag. -/
theorem art_T3_kanStaken (v : Bool) : art_T3_stembureau = 4 ∧ art_T9_beslissing 2 2 v = v ∧ art_T9_beslissing 3 1 v = true ∧ art_T9_beslissing 1 3 v = false := by cases v <;> decide

/-- Een statenlid neemt één volmacht aan en geen tweede, en alleen op papier, vooraf en van een lid dat wil. Elektronisch kan het alleen in een kiescollege. -/
theorem art_T4_elkeEis (a s g : Bool) (n : Nat) : art_T4_lid2_geldig ⟨a, s, false, g, n⟩ = true ↔ a = true ∧ s = true ∧ g = true ∧ n = 0 := by
  cases a <;> cases s <;> cases g <;> simp [art_T4_lid2_geldig, art_T4_lid2_maximumVolmachten]

/-- Eén biljet te veel maakt de stemming nietig; precies evenveel biljetten als leden en gemachtigden niet. -/
theorem art_T6_eenTeVeel (l g : Nat) : art_T6_nietig (l + g) l g = false ∧ art_T6_nietig (l + g + 1) l g = true := by simp [art_T6_nietig]

/-- **Na een ontbinding telt soms de bevolking van vier maanden eerder.** Bij een kandidaatstelling in februari is dat 1 oktober van het jaar ervoor, in mei 1 januari en in juni
1 februari. Zijn de cijfers er op tijd, dan geldt altijd 1 januari. -/
theorem art_U2_vierMaanden (o : Bool) : [2, 4, 5, 6].map (fun m => art_U2_peildatum ⟨2026, m, 12⟩ true false) = [⟨2025, 10, 1⟩, ⟨2025, 12, 1⟩, ⟨2026, 1, 1⟩, ⟨2026, 2, 1⟩] ∧
    art_U2_peildatum ⟨2026, 6, 12⟩ o true = ⟨2026, 1, 1⟩ ∧ art_U2_peildatum ⟨2026, 6, 12⟩ false o = ⟨2026, 1, 1⟩ := by cases o <;> decide

/-- De stemwaarde van het kiescollege in ronde getallen: tienduizend kiezers op tien leden is tien per honderdste lid, en duizend inwoners per kiezer maakt daar tienduizend van. -/
theorem art_Ua4_rondeGetallen : art_Ua4_stemwaarde 10000 10 1000 1 = 10000 := by decide

end Wetgeving.Kieswet
