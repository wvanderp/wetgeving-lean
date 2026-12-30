import Wetgeving.Rijk.Gemeentewet.H11.OpenbareOrde

/-!
# Gemeentewet, hoofdstuk XI: de bevoegdheden van de burgemeester naast elkaar

Stellingen over de grenzen van bevelen, sluitingen en noodrecht. Geen ander bestand hangt hiervan af.
-/

namespace Wetgeving.Gemeentewet

/-! ## Gewone bevelen (art. 171–174) -/

/-- **De burgemeester tekent, het college beslist.** Zonder een van de twee is de overeenkomst niet compleet. -/
theorem art171_tekenenEnBeslissen (b o : Bool) : rechtshandelingVolledig b o = (b && o) := by cases b <;> cases o <;> decide

/-- **Voor een bevel is vrees genoeg, maar noodzaak altijd nodig.** Zonder bevel optreden kan alleen tegen een overtreding die de openbare orde raakt (lid 2). -/
theorem art172_vreesOfVerstoring : art172_lid3_grondVoorBevel false true true = true ∧ art172_lid3_grondVoorBevel true false true = true ∧
    art172_lid3_grondVoorBevel true true false = false ∧ art172_lid2_grondVoorOptreden true false = false ∧ art172_lid2_grondVoorOptreden false true = false ∧
    art172_lid2_grondVoorOptreden true true = true := by decide

/-- **De commissaris stuurt alleen als het de gemeente te boven gaat**, en dan nog alleen als dat noodzakelijk is. -/
theorem art172_lid4_bovenplaatselijk (v n : Bool) : art172_lid4_aanwijzing false v n = false ∧ art172_lid4_aanwijzing true v n = (v && n) := by
  cases v <;> cases n <;> decide

/-- **In een café mag de burgemeester ingrijpen voor de veiligheid, bij iemand thuis niet op grond van art. 174.** -/
theorem art174_cafeEnThuis (n : Bool) : art174_lid2_grondVoorBevel { voorPubliekOpenstaandGebouw := true } n = n ∧ art174_lid2_grondVoorBevel {} n = false := by
  cases n <;> decide

/-! ## Het gebiedsverbod (art. 172a) -/

/-- **Verspreide dagen: hoogstens negentig, binnen twee jaar.** Dag 91 is te veel, en een dag precies twee jaar na de eerste valt er net buiten. Een lijst zonder dagen is geen bevel. -/
theorem art172a_lid6_verspreid : let d := Datum.nr ⟨2026, 3, 1⟩
    (Bevelsduur.verspreid ((List.range 90).map (d + ·))).toegestaan = true ∧ (Bevelsduur.verspreid ((List.range 91).map (d + ·))).toegestaan = false ∧
    (Bevelsduur.verspreid [d, Datum.nr ⟨2028, 2, 29⟩]).toegestaan = true ∧ (Bevelsduur.verspreid [d, d + 1, Datum.nr ⟨2028, 3, 1⟩]).toegestaan = false ∧
    (Bevelsduur.verspreid [d, d]).toegestaan = true ∧ (Bevelsduur.verspreid [d, d - 1]).toegestaan = false ∧ (Bevelsduur.verspreid []).toegestaan = false := by decide +kernel

/-- **Een stadionverbod van de KNVB kan genoeg zijn voor een gebiedsverbod**, ook als iemand de orde nog niet verstoorde, zolang de vrees ernstig is. Moet hij zich elders melden, dan moet die
burgemeester het weten. -/
theorem art172a_lid2_stadionverbod (i : Bevelsinhoud) : let b : Ordebevel := { aan := .privateSanctie, inhoud := i, duur := .periode 3 [], ernstigeVrees := true }
    b.rechtmatig = true ∧ ({ b with ernstigeVrees := false } : Ordebevel).rechtmatig = false ∧ ({ b with meldenElders := some false } : Ordebevel).rechtmatig = false := by
  cases i <;> decide

/-- **Een bevel namens een andere burgemeester staat of valt met het eigen bevel**, en elk van de vier eisen telt. -/
theorem art172a_lid3_namens (b : Ordebevel) (a o t c : Bool) :
    b.ookNamens ⟨a, o, t, c⟩ = true ↔ b.rechtmatig = true ∧ a = true ∧ o = true ∧ t = true ∧ c = true := by
  simp [Ordebevel.ookNamens, and_assoc]

/-- **Verzwaren mag, verlichten moet.** Voor allebei zijn nieuwe feiten nodig. Intrekken moet zodra het bevel niet meer nodig is, en ontheffing is een gunst. -/
theorem art172a_verzwarenOfVerlichten : Bevelswijziging.tenNadele.regel true = some false ∧ Bevelswijziging.tenGunste.regel true = some true ∧
    Bevelswijziging.tenNadele.regel false = none ∧ Bevelswijziging.tenGunste.regel false = none ∧
    (∀ n, Bevelswijziging.intrekking.regel n = some true ∧ Bevelswijziging.ontheffing.regel n = some false) := by decide

/-! ## Het bevel aan ouders (art. 172b) -/

/-- **Een avondklok ligt in de nacht.** Van 20 tot 6 uur mag, van middernacht tot 5 uur ook. Van 19 uur of tot 7 uur is te ruim, en van 5 uur 's ochtends tot 22 uur is geen avondklok maar
huisarrest: begin en einde liggen dan wel in de nacht, maar de dag ertussen niet. -/
theorem art172b_avondklok : avondklokInOrde 20 6 = true ∧ avondklokInOrde 0 5 = true ∧ avondklokInOrde 24 5 = true ∧ avondklokInOrde 21 24 = true ∧
    avondklokInOrde 19 6 = false ∧ avondklokInOrde 20 7 = false ∧ avondklokInOrde 5 22 = false ∧ avondklokInOrde 6 20 = false ∧ avondklokInOrde 25 26 = false ∧
    avondklokInOrde 22 22 = false ∧ avondklokInOrde 23 0 = true ∧ avondklokInOrde 20 25 = false ∧ avondklokInOrde 24 0 = false ∧ avondklokInOrde 23 24 = true := by decide

/-- **Voor een kind van elf kan een bevel van drie maanden, met twee andere begeleiders; niet voor vier maanden en niet met drie.** -/
theorem art172b_grenzen : let b : Gezagsbevel :=
      { geboren := ⟨2015, 6, 1⟩, gegeven := ⟨2027, 5, 31⟩, herhaaldelijkInGroep := true, ernstigeVrees := true, maanden := 3
        tijdvak := some (21, 5), andereBegeleiders := 2 }
    b.rechtmatig = true ∧ ({ b with tijdvak := none } : Gezagsbevel).rechtmatig = true ∧ ({ b with maanden := 4 } : Gezagsbevel).rechtmatig = false ∧
    ({ b with andereBegeleiders := 3 } : Gezagsbevel).rechtmatig = false ∧ ({ b with tijdvak := some (5, 21) } : Gezagsbevel).rechtmatig = false ∧
    ({ b with gegeven := ⟨2027, 6, 1⟩ } : Gezagsbevel).rechtmatig = false ∧ ({ b with herhaaldelijkInGroep := false } : Gezagsbevel).rechtmatig = false ∧
    ({ b with ernstigeVrees := false } : Gezagsbevel).rechtmatig = false := by decide +kernel

/-! ## Sluiting van een woning (art. 174a) -/

/-- **Wie eerder een overlastpand had, kan een nieuwe woning al bij vrees kwijtraken**, maar alleen met alle drie: ernstige vrees, de eerdere sluiting en aanwijzingen dat hij het weer zo doet. -/
theorem art174a_lid2_alleDrie (v e a : Bool) : art174a_lid2_grond v e a = true ↔ v = true ∧ e = true ∧ a = true := by
  simp [art174a_lid2_grond, and_assoc]

/-- **Een sluiting zonder grond kost de bewoner niets en geeft niemand toegang.** -/
theorem art174a_zonderGrond (b : Art174a_Besluit) (h : b.rechtmatig = false) (w v r p : Nat) (o s : Bool) (u : Option Nat) :
    b.verhaalbareKosten w v r = 0 ∧ b.dwangbevel w v r p = 0 ∧ b.magBetreden o s u = false := by
  simp [Art174a_Besluit.verhaalbareKosten, Art174a_Besluit.dwangbevel, Art174a_Besluit.magBetreden, h]

/-- **Bewoners krijgen eerst de kans om het zelf op te lossen**, behalve als daar geen tijd voor is. -/
theorem art174a_lid4_eersteKans : art174a_lid4_begunstigingstermijnVereist false = true ∧ art174a_lid4_begunstigingstermijnVereist true = false := by decide

/-! ## Noodrecht (art. 174b–176) -/

/-- **Fouilleren bij spoed kan twaalf uur, geen dertien.** Is de aanwijzing alleen mondeling gegeven en nooit opgeschreven, dan is zij niet rechtmatig. -/
theorem art174b_twaalfUur : let a : Spoedaanwijzing := { verstoringDoorWapensOfVrees := true, onvoorzienEnSpoedeisend := true, overlegOfficier := true, uren := 12, striktNoodzakelijk := true, raadIngelicht := true }
    a.rechtmatig = true ∧ ({ a with uren := 13 } : Spoedaanwijzing).rechtmatig = false ∧ ({ a with mondelingAlsnogOpSchrift := some true } : Spoedaanwijzing).rechtmatig = true ∧
    ({ a with mondelingAlsnogOpSchrift := some false } : Spoedaanwijzing).rechtmatig = false ∧ ({ a with overlegOfficier := false } : Spoedaanwijzing).rechtmatig = false := by decide

/-- **Bij dreigende rellen kan wel een noodbevel, geen noodverordening.** Art. 175 noemt ook de ernstige vrees, art. 176 vraagt dat de omstandigheid "zich voordoet". Van de Grondwet mag geen van
beide afwijken, van andere regels wel. -/
theorem art175_art176_vrees (n : Noodverordening) (uur : Nat) (h : n.omstandigheid = none) : art175_lid1_grondVoorBevel none true true = true ∧ n.geldt uur = false ∧
    art175_lid1_grondVoorBevel (some .ramp) false true = true ∧ (∀ r, art176_lid1_afwijkingToegestaan r = true ↔ r ≠ .grondwet) := by
  refine ⟨rfl, by simp [Noodverordening.geldt, h], rfl, fun r => by cases r <;> decide⟩

/-- **Na een nee van de raad heeft de burgemeester precies een etmaal voor beroep.** Beroep op het laatste uur houdt de noodverordening overeind, een uur later niet, en beroep van vóór de
vergadering telt niet. -/
theorem art176_lid4_etmaal : let n : Noodverordening := { omstandigheid := some .ramp, nodig := true, bekendgemaakt := 0, vergaderingen := [⟨100, 37, 30, false⟩] }
    ({ n with beroep := some 124 } : Noodverordening).geldt 130 = true ∧ ({ n with beroep := some 125 } : Noodverordening).geldt 130 = false ∧
    ({ n with beroep := some 100 } : Noodverordening).geldt 130 = true ∧ ({ n with beroep := some 99 } : Noodverordening).geldt 130 = false := by decide

/-- **De commissaris kan een noodverordening meteen stilleggen, maar niet meer nadat de raad ja heeft gezegd.** Intrekken door de burgemeester werkt ook meteen, en altijd. -/
theorem art176_lid6_opschorten : let n : Noodverordening := { omstandigheid := some .oproerigeBeweging, nodig := true, bekendgemaakt := 0, opgeschort := some 50 }
    let ja : Noodverordening := { n with vergaderingen := [⟨40, 37, 30, true⟩] }
    n.geldt 49 = true ∧ n.geldt 50 = false ∧ ja.geldt 50 = true ∧ ja.geldt 39 = true ∧ ({ ja with ingetrokken := some 60 } : Noodverordening).geldt 60 = false ∧
    ({ ja with ingetrokken := some 60 } : Noodverordening).geldt 59 = true := by decide

/-- **Het ja van de raad werkt niet terug.** Legt de commissaris de noodverordening op uur 50 stil en bekrachtigt de raad haar op uur 60, dan geldt zij in de uren ertussen niet. Een nee van de raad maakt
de opschorting niet ongedaan, ook niet zolang de termijn voor beroep loopt. -/
theorem art176_lid6_nietTerug : let n : Noodverordening := { omstandigheid := some .ramp, nodig := true, bekendgemaakt := 0, opgeschort := some 50 }
    let ja : Noodverordening := { n with vergaderingen := [⟨60, 37, 30, true⟩] }
    ja.geldt 55 = false ∧ ja.geldt 60 = true ∧ ({ n with vergaderingen := [⟨60, 37, 30, false⟩] } : Noodverordening).geldt 61 = false := by decide

/-- **Een noodverordening op de lichtkrant moet later ook in het gemeenteblad**, en wel daarna en snel genoeg. Stond zij er meteen in, dan is dat genoeg. -/
theorem art176_lid1_lichtkrant (s : Bool) : let n : Noodverordening := { omstandigheid := some .ramp, nodig := true, bekendgemaakt := 10 }
    ({ n with inGemeenteblad := true } : Noodverordening).gemeentebladInOrde s = true ∧ n.gemeentebladInOrde s = false ∧
    ({ n with mededeling := some 10 } : Noodverordening).gemeentebladInOrde s = s ∧ ({ n with mededeling := some 9 } : Noodverordening).gemeentebladInOrde s = false := by
  cases s <;> decide

/-- **Raad, commissaris en parket moeten het alle drie weten.** -/
theorem art176_lid2_alleDrie (r c h : Bool) : art176_lid2_ingelicht r c h = true ↔ r = true ∧ c = true ∧ h = true := by simp [art176_lid2_ingelicht, and_assoc]

/-- **Het beroep van de burgemeester gaat in uren, niet in weken.** De regels over termijnen van hoofdstuk 6 Awb en die over administratief beroep van afdeling 7.3 gelden niet; andere bepalingen wel. De
commissaris heeft twee dagen, en de verordening blijft zo lang van kracht. -/
theorem art176_lid5_inUren (x : Bool) : art176_lid5_awbGeldt true x = false ∧ art176_lid5_awbGeldt x true = false ∧ art176_lid5_awbGeldt false false = true ∧
    art176_lid4_beslisuur 124 = 172 ∧
    ({ omstandigheid := some .ramp, nodig := true, bekendgemaakt := 0, vergaderingen := [⟨100, 37, 30, false⟩], beroep := some 124 } : Noodverordening).geldt 172 = true := by
  cases x <;> decide

/-! ## Overdracht (art. 178) -/

/-- **Alles tegelijk of niets.** De burgemeester draagt alleen over aan een eigen commissie, als de bevoegdheid zich daarvoor leent, na voorhang bij de raad en met een bekendgemaakt besluit. Een
bevel op grond van art. 172 kan nooit worden overgedragen. -/
theorem art178_alleEisen (o : Overdracht) (b : Burgemeestersbevoegdheid) (x : Bekendmakingswet.Beschikbaarstelling) :
    (o.doorBurgemeester b x = true ↔ o.eigenCommissie = true ∧ o.aardVerzetZich = false ∧ o.voorgehangen = true ∧ b.overdraagbaar = true ∧ overdrachtBekendgemaakt x = true) ∧
    o.doorBurgemeester .art172 x = false := by
  constructor
  · simp [Overdracht.doorBurgemeester, and_assoc]
  · simp [Overdracht.doorBurgemeester, Burgemeestersbevoegdheid.overdraagbaar]

end Wetgeving.Gemeentewet
