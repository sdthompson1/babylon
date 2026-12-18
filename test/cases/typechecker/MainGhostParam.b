module MainGhostParam
interface {
    // main is not allowed to take any parameters, not even ghost ones.
    function main(ghost x: i32)
    {
    }
}
